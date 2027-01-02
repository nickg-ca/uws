//! Partial module checks, RSP bound injection, global compositional bundle merge,
//! and standalone / whole-kernel compositional verification entry points.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet, VecDeque};
use std::sync::{Arc, Condvar, Mutex};
use std::time::Instant;

use uws_x86_ct::isa::model::{ReleasePointSpec, X86Inst};
use uws_x86_ct::symbolic::block::check_symbolic_block_cert;
use uws_x86_ct::symbolic::cert::SymbolicPolicy;
use uws_x86_ct::symbolic::cert::{BlockCert, FuncCert, check_func_wf_exec};
use uws_x86_ct::symbolic::domain::{RegionKind, SymNode};
use uws_x86_ct::symbolic::step::MemAccessCert;

use super::super::secrecy_policy::{
    build_frontend_secrecy_layout_with_ret, build_pod_vault_secrecy_layout_with_ret,
    build_secrecy_steady_state_layout_with_ret, enforce_pod_vault_secrecy_policy_gate,
    enforce_secrecy_policy_gate, expand_secrecy_static_refs, resolve_pod_vault_release_points,
    resolve_secrecy_release_points,
};
use super::super::steady_state::{
    STEADY_STATE_STACK_BYTES, SafetyCertSummary, StaticGlobalRegion, SteadyStatePlacement,
    build_frontend_serve_loop_safety_layout, build_pod_vault_safety_layout,
    build_serve_loop_safety_layout, build_steady_state_layout, build_uws_irq_eoi_isr_cert,
    collect_frontend_globals, collect_pod_vault_globals, collect_steady_state_globals,
    compute_transitive_static_refs,
};
use uws_ct_dag::dag::SymDag;
use uws_ct_dag::pe::PeSections;
use uws_ct_explorer::cert_cache::{
    build_layout_cache_key_and_manifest, build_spec_cache_key_and_manifest, cache_dir,
    cache_enabled, cache_stats, load_and_rebase_cached_unit, record_cache_hit, record_cache_miss,
    reset_cache_stats, write_cached_unit,
};
use uws_ct_explorer::contracts::bind::enforce_declared_exit_spec_with_release;
pub use uws_ct_explorer::contracts::project_nv::check_partial_module_bundle;
pub use uws_ct_explorer::contracts::rsp_bounds::{
    check_safety_block_exec_mirror, check_safety_func_stack_ok_mirror,
    ensure_safety_func_stack_steps, ensure_safety_rsp_bounds_in_func,
};
use uws_ct_explorer::contracts::types::{
    BoundaryCallEdge, BoundaryContractTable, BoundaryModuleId, CompositionalUnitCert,
    DEFAULT_MODULE_DEADLINE_SECS, DEFAULT_STEADY_STATE_SENTINEL_RIP, DeclaredFnSpec,
    ModuleCertResult, find_module_rip, secrecy_module_timeout_secs,
};
use uws_ct_explorer::explorer::{
    BundleBuilder, OwnedAltExitSpec, OwnedBlockCert, OwnedCertifiedFunc, OwnedFuncCert,
    OwnedFuncReleaseCert, OwnedSteadyStateLayout, OwnedTermCert, SafetyExplorerConfig,
    SecrecyExplorerConfig, build_uws_irq_eoi_isr_release_cert, check_owned_safety_bundle,
    check_owned_secrecy_bundle, check_partial_secrecy_bundle, decode_at_rip,
    diagnose_owned_secrecy_bundle,
};

// ============================================================================
// Phase Profiling + Static LPT Priority Heuristic + Dynamic Workqueue
// ============================================================================

fn profile_enabled(verbose: bool) -> bool {
    verbose
        || std::env::var("UWS_VERIFY_PROFILE")
            .is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
}

struct PhaseStats {
    tag: &'static str,
    root_ms: u128,
    root_cache_hit: bool,
    pool_wall_ms: u128,
    full_units: usize,
    full_sum_ms: u128,
    proj_hits: usize,
    proj_sum_ms: u128,
    proj_fallbacks: usize,
    fallback_sum_ms: u128,
    cache_hits: usize,
    cache_misses: usize,
    speculative_unused: usize,
    merge_prep_ms: u128,
    check_bundle_ms: u128,
    module_timings: Vec<(String, u128)>,
}

impl PhaseStats {
    fn print(&self, show_top: bool) {
        let root_src = if self.root_cache_hit {
            "cache"
        } else {
            "synth"
        };
        eprintln!(
            "[{}-phases] pool_wall={:.2}s | root={:.2}s ({root_src}) | full={} (sum={:.2}s) | proj={} hit (sum={:.2}s), {} fallback (sum={:.2}s) | cache={}/{} hit/miss | spec_unused={} | merge={:.2}s | check_{}_bundle={:.2}s",
            self.tag,
            (self.pool_wall_ms as f64) / 1000.0,
            (self.root_ms as f64) / 1000.0,
            self.full_units,
            (self.full_sum_ms as f64) / 1000.0,
            self.proj_hits,
            (self.proj_sum_ms as f64) / 1000.0,
            self.proj_fallbacks,
            (self.fallback_sum_ms as f64) / 1000.0,
            self.cache_hits,
            self.cache_misses,
            self.speculative_unused,
            (self.merge_prep_ms as f64) / 1000.0,
            self.tag,
            (self.check_bundle_ms as f64) / 1000.0,
        );
        if show_top && !self.module_timings.is_empty() {
            let mut sorted = self.module_timings.clone();
            sorted.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            eprintln!("[{}-phases] top-10 slowest units:", self.tag);
            for (rank, (label, ms)) in sorted.iter().take(10).enumerate() {
                eprintln!(
                    "  {:2}. {:<48} {:>7.2}s",
                    rank + 1,
                    label,
                    (*ms as f64) / 1000.0
                );
            }
        }
    }
}

/// Fast static LPT priority score per contract `entry_rip`: reachable internal `.text` bytes
/// stopping at other boundary entries (bounded so total cost is a few milliseconds).
fn compute_module_priorities(pe: &PeSections, table: &BoundaryContractTable) -> HashMap<u64, u64> {
    const MAX_BYTES_PER_MOD: u64 = 128 * 1024;
    const MAX_INSTS_PER_MOD: usize = 16_384;

    let code_end = pe.code_base.saturating_add(pe.code.len() as u64);
    let boundary_rips: HashSet<u64> = table.contracts.iter().map(|c| c.entry_rip).collect();
    let mut out = HashMap::with_capacity(table.contracts.len());

    for c in &table.contracts {
        let entry = c.entry_rip;
        if entry < pe.code_base || entry >= code_end {
            out.insert(entry, 0);
            continue;
        }
        let mut visited: HashSet<u64> = HashSet::new();
        let mut work: Vec<u64> = vec![entry];
        let mut total_bytes: u64 = 0;
        let mut inst_count: usize = 0;

        while let Some(mut rip) = work.pop() {
            while rip >= pe.code_base
                && rip < code_end
                && inst_count < MAX_INSTS_PER_MOD
                && total_bytes < MAX_BYTES_PER_MOD
                && visited.insert(rip)
            {
                let Ok((inst, len)) = decode_at_rip(pe.code_base, &pe.code, rip) else {
                    break;
                };
                let len_u64 = len as u64;
                total_bytes = total_bytes.saturating_add(len_u64);
                inst_count += 1;
                let next = rip.wrapping_add(len_u64);
                match inst {
                    X86Inst::Jmp { target } => {
                        if target >= pe.code_base
                            && target < code_end
                            && (target == entry || !boundary_rips.contains(&target))
                            && !visited.contains(&target)
                        {
                            work.push(target);
                        }
                        break;
                    }
                    X86Inst::Jcc { target, .. } => {
                        if target >= pe.code_base
                            && target < code_end
                            && (target == entry || !boundary_rips.contains(&target))
                            && !visited.contains(&target)
                        {
                            work.push(target);
                        }
                        rip = next;
                    }
                    X86Inst::Call { target } => {
                        if target >= pe.code_base
                            && target < code_end
                            && (target == entry || !boundary_rips.contains(&target))
                            && !visited.contains(&target)
                        {
                            work.push(target);
                        }
                        rip = next;
                    }
                    X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => break,
                    X86Inst::Hlt => {
                        if next >= pe.code_base && next < code_end && !visited.contains(&next) {
                            work.push(next);
                        }
                        break;
                    }
                    _ => {
                        rip = next;
                    }
                }
            }
        }
        out.insert(entry, total_bytes);
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SchedJob {
    Root,
    Full {
        rip: u64,
        variant: usize,
        full_nv: u16,
        speculative: bool,
    },
    Subset {
        rip: u64,
        variant: usize,
        nv_mask: u16,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PrioritizedJob {
    priority: u64,
    kind_rank: u8, // 2 = Root, 1 = Full, 0 = Subset
    key: (u64, usize, u16),
    job: SchedJob,
}

impl Ord for PrioritizedJob {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.priority
            .cmp(&other.priority)
            .then_with(|| self.kind_rank.cmp(&other.kind_rank))
            .then_with(|| Reverse(self.key).cmp(&Reverse(other.key)))
    }
}

impl PartialOrd for PrioritizedJob {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

struct RootRunOutcome {
    unit: CompositionalUnitCert,
    layout: OwnedSteadyStateLayout,
    elapsed_ms: u128,
    cache_hit: bool,
}

struct FullRunOutcome {
    unit: CompositionalUnitCert,
    elapsed_ms: u128,
    cache_hit: bool,
    label: String,
}

struct SubsetRunOutcome {
    unit: CompositionalUnitCert,
    projected: bool,
    proj_ms: u128,
    fallback_ms: u128,
    cache_hit: bool,
    label: String,
}

struct SchedulerResult {
    root: RootRunOutcome,
    module_units: Vec<CompositionalUnitCert>,
    stats: PhaseStats,
}

/// Unified dynamic LPT priority Condvar scheduler shared by M2 and M3.
///
/// Overlaps `Root` (`run_network` / `serve_loop`) with statically reachable full-`nv_mask`
/// variant-0 contracts from `t=0`. Dead/unreachable speculative contracts never abort the run
/// (their errors are only surfaced if demanded) and are deferred once `Root` completes.
/// Whenever a `Full` finishes, any waiting subset `nv_mask` requests for that `(rip, variant)`
/// are woken immediately.
#[allow(clippy::too_many_arguments)]
fn run_compositional_scheduler<FRoot, FFull, FSubset>(
    tag: &'static str,
    worker_prefix: &'static str,
    max_workers: usize,
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    priorities: &HashMap<u64, u64>,
    run_root: FRoot,
    run_full: FFull,
    run_subset: FSubset,
) -> Result<SchedulerResult, String>
where
    FRoot: Fn() -> Result<RootRunOutcome, String> + Sync,
    FFull: Fn(u64, usize, u16) -> Result<FullRunOutcome, String> + Sync,
    FSubset:
        Fn(u64, usize, u16, &Arc<CompositionalUnitCert>) -> Result<SubsetRunOutcome, String> + Sync,
{
    let t_pool = Instant::now();

    struct WorkState {
        root_done: bool,
        root_result: Option<RootRunOutcome>,
        heap: BinaryHeap<PrioritizedJob>,
        queued_non_spec: usize,
        active_non_spec: usize,
        full_scheduled: HashSet<(u64, usize)>,
        full_units: HashMap<(u64, usize), Arc<CompositionalUnitCert>>,
        full_errors: HashMap<(u64, usize), String>,
        waiting_subsets: HashMap<(u64, usize), Vec<u16>>,
        demanded_keys: HashSet<(u64, usize, u16)>,
        completed_units: HashMap<(u64, usize, u16), Arc<CompositionalUnitCert>>,
        first_err: Option<String>,
        done: bool,
        full_units_done: usize,
        full_sum_ms: u128,
        proj_hits: usize,
        proj_sum_ms: u128,
        proj_fallbacks: usize,
        fallback_sum_ms: u128,
        cache_hits: usize,
        cache_misses: usize,
        module_timings: Vec<(String, u128)>,
    }

    let mut initial_heap = BinaryHeap::new();
    let mut initial_full_scheduled = HashSet::new();

    initial_heap.push(PrioritizedJob {
        priority: u64::MAX,
        kind_rank: 2,
        key: (0, 0, 0),
        job: SchedJob::Root,
    });

    // Pre-seed statically reachable primary (variant 0) contracts as speculative LPT jobs.
    let mut preseed_rips: Vec<(u64, u64, u16)> = Vec::new();
    for c in &table.contracts {
        if c.id == BoundaryModuleId::IsrEoi || !func_static_refs.contains_key(&c.entry_rip) {
            continue;
        }
        let prio = priorities.get(&c.entry_rip).copied().unwrap_or(0);
        preseed_rips.push((prio, c.entry_rip, c.spec.preserved_nonvol_mask()));
    }
    preseed_rips.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    for (prio, rip, full_nv) in preseed_rips {
        if initial_full_scheduled.insert((rip, 0)) {
            initial_heap.push(PrioritizedJob {
                priority: prio,
                kind_rank: 1,
                key: (rip, 0, full_nv),
                job: SchedJob::Full {
                    rip,
                    variant: 0,
                    full_nv,
                    speculative: true,
                },
            });
        }
    }

    let state = Mutex::new(WorkState {
        root_done: false,
        root_result: None,
        heap: initial_heap,
        queued_non_spec: 1, // Root
        active_non_spec: 0,
        full_scheduled: initial_full_scheduled,
        full_units: HashMap::new(),
        full_errors: HashMap::new(),
        waiting_subsets: HashMap::new(),
        demanded_keys: HashSet::new(),
        completed_units: HashMap::new(),
        first_err: None,
        done: false,
        full_units_done: 0,
        full_sum_ms: 0,
        proj_hits: 0,
        proj_sum_ms: 0,
        proj_fallbacks: 0,
        fallback_sum_ms: 0,
        cache_hits: 0,
        cache_misses: 0,
        module_timings: Vec::new(),
    });
    let cv = Condvar::new();

    let enqueue_stubs = |guard: &mut WorkState, root_unit: &CompositionalUnitCert| {
        let mut q: VecDeque<(u64, usize, u16)> = VecDeque::new();
        let mut initial_keys: Vec<(u64, usize, u16)> =
            root_unit.stub_targets.values().copied().collect();
        initial_keys.sort_unstable();
        initial_keys.dedup();
        for k in initial_keys {
            q.push_back(k);
        }
        while let Some((rip, variant, nv_mask)) = q.pop_front() {
            if !guard.demanded_keys.insert((rip, variant, nv_mask)) {
                continue;
            }
            if let Some(full_u) = guard.full_units.get(&(rip, variant)).cloned() {
                if nv_mask == full_u.key.2 {
                    let mut child_keys: Vec<(u64, usize, u16)> =
                        full_u.stub_targets.values().copied().collect();
                    child_keys.sort_unstable();
                    child_keys.dedup();
                    guard
                        .completed_units
                        .insert((rip, variant, nv_mask), full_u);
                    for ck in child_keys {
                        q.push_back(ck);
                    }
                } else {
                    let prio = priorities.get(&rip).copied().unwrap_or(0);
                    guard.heap.push(PrioritizedJob {
                        priority: prio,
                        kind_rank: 0,
                        key: (rip, variant, nv_mask),
                        job: SchedJob::Subset {
                            rip,
                            variant,
                            nv_mask,
                        },
                    });
                    guard.queued_non_spec += 1;
                }
            } else if let Some(err) = guard.full_errors.get(&(rip, variant)).cloned() {
                if guard.first_err.is_none() {
                    guard.first_err = Some(err);
                }
                return;
            } else {
                guard
                    .waiting_subsets
                    .entry((rip, variant))
                    .or_default()
                    .push(nv_mask);
                if guard.full_scheduled.insert((rip, variant)) {
                    let Some(contract) = table.lookup_by_rip(rip) else {
                        if guard.first_err.is_none() {
                            guard.first_err = Some(format!(
                                "compositional merge: unknown boundary RIP {rip:#x}"
                            ));
                        }
                        return;
                    };
                    if contract.id == BoundaryModuleId::IsrEoi {
                        if guard.first_err.is_none() {
                            guard.first_err = Some(format!(
                                "compositional merge: non-IRQ Call targets ISR `{}` @ {rip:#x}",
                                contract.id.name()
                            ));
                        }
                        return;
                    }
                    let Some(base_spec) = contract.spec_variant(variant) else {
                        if guard.first_err.is_none() {
                            guard.first_err = Some(format!(
                                "compositional merge: unknown variant {variant} for `{}` @ {rip:#x}",
                                contract.id.name()
                            ));
                        }
                        return;
                    };
                    let full_nv = base_spec.preserved_nonvol_mask();
                    let prio = priorities.get(&rip).copied().unwrap_or(0);
                    guard.heap.push(PrioritizedJob {
                        priority: prio,
                        kind_rank: 1,
                        key: (rip, variant, full_nv),
                        job: SchedJob::Full {
                            rip,
                            variant,
                            full_nv,
                            speculative: false,
                        },
                    });
                    guard.queued_non_spec += 1;
                }
            }
        }
    };

    let worker_cnt = max_workers.max(1);
    std::thread::scope(|s| -> Result<(), String> {
        let mut handles = Vec::with_capacity(worker_cnt);
        for wi in 0..worker_cnt {
            let st_ref = &state;
            let cv_ref = &cv;
            let root_ref = &run_root;
            let full_ref = &run_full;
            let sub_ref = &run_subset;
            let stack_sz = if wi == 0 {
                128 * 1024 * 1024
            } else {
                64 * 1024 * 1024
            };
            let h = std::thread::Builder::new()
                .name(format!("{worker_prefix}-w{wi}"))
                .stack_size(stack_sz)
                .spawn_scoped(s, move || {
                    loop {
                        let job = {
                            let mut guard = st_ref.lock().unwrap();
                            loop {
                                if guard.first_err.is_some() || guard.done {
                                    return;
                                }
                                if guard.root_done
                                    && guard.queued_non_spec == 0
                                    && guard.active_non_spec == 0
                                    && guard.waiting_subsets.is_empty()
                                {
                                    guard.done = true;
                                    cv_ref.notify_all();
                                    return;
                                }
                                if let Some(pjob) = guard.heap.pop() {
                                    match pjob.job {
                                        SchedJob::Full {
                                            rip,
                                            variant,
                                            speculative: true,
                                            ..
                                        } => {
                                            // If root already finished and nothing currently demands
                                            // this speculative unit, defer it instead of wasting CPU.
                                            if guard.root_done
                                                && !guard
                                                    .waiting_subsets
                                                    .contains_key(&(rip, variant))
                                            {
                                                guard.full_scheduled.remove(&(rip, variant));
                                                continue;
                                            }
                                            break pjob.job;
                                        }
                                        _ => {
                                            guard.queued_non_spec -= 1;
                                            guard.active_non_spec += 1;
                                            break pjob.job;
                                        }
                                    }
                                }
                                guard = cv_ref.wait(guard).unwrap();
                            }
                        };

                        match job {
                            SchedJob::Root => match root_ref() {
                                Ok(outcome) => {
                                    let mut guard = st_ref.lock().unwrap();
                                    guard.active_non_spec -= 1;
                                    guard.root_done = true;
                                    if outcome.cache_hit {
                                        guard.cache_hits += 1;
                                    } else {
                                        guard.cache_misses += 1;
                                    }
                                    enqueue_stubs(&mut guard, &outcome.unit);
                                    guard.root_result = Some(outcome);
                                    cv_ref.notify_all();
                                }
                                Err(err) => {
                                    let mut guard = st_ref.lock().unwrap();
                                    guard.active_non_spec -= 1;
                                    if guard.first_err.is_none() {
                                        guard.first_err = Some(err);
                                    }
                                    cv_ref.notify_all();
                                    return;
                                }
                            },
                            SchedJob::Full {
                                rip,
                                variant,
                                full_nv,
                                speculative,
                            } => match full_ref(rip, variant, full_nv) {
                                Ok(outcome) => {
                                    let arc_u = Arc::new(outcome.unit);
                                    let mut guard = st_ref.lock().unwrap();
                                    if !speculative {
                                        guard.active_non_spec -= 1;
                                    }
                                    guard.full_units_done += 1;
                                    guard.full_sum_ms += outcome.elapsed_ms;
                                    if outcome.cache_hit {
                                        guard.cache_hits += 1;
                                    } else {
                                        guard.cache_misses += 1;
                                    }
                                    guard
                                        .module_timings
                                        .push((outcome.label, outcome.elapsed_ms));
                                    guard.full_units.insert((rip, variant), Arc::clone(&arc_u));
                                    if let Some(waiters) =
                                        guard.waiting_subsets.remove(&(rip, variant))
                                    {
                                        for nv_mask in waiters {
                                            if nv_mask == full_nv {
                                                guard.completed_units.insert(
                                                    (rip, variant, nv_mask),
                                                    Arc::clone(&arc_u),
                                                );
                                                enqueue_stubs(&mut guard, &arc_u);
                                            } else {
                                                let prio =
                                                    priorities.get(&rip).copied().unwrap_or(0);
                                                guard.heap.push(PrioritizedJob {
                                                    priority: prio,
                                                    kind_rank: 0,
                                                    key: (rip, variant, nv_mask),
                                                    job: SchedJob::Subset {
                                                        rip,
                                                        variant,
                                                        nv_mask,
                                                    },
                                                });
                                                guard.queued_non_spec += 1;
                                            }
                                        }
                                    }
                                    cv_ref.notify_all();
                                }
                                Err(err) => {
                                    let mut guard = st_ref.lock().unwrap();
                                    if !speculative {
                                        guard.active_non_spec -= 1;
                                    }
                                    let is_demanded =
                                        guard.waiting_subsets.contains_key(&(rip, variant));
                                    if !speculative || is_demanded {
                                        if guard.first_err.is_none() {
                                            guard.first_err = Some(err);
                                        }
                                        cv_ref.notify_all();
                                        return;
                                    } else {
                                        guard.full_errors.insert((rip, variant), err);
                                        cv_ref.notify_all();
                                    }
                                }
                            },
                            SchedJob::Subset {
                                rip,
                                variant,
                                nv_mask,
                            } => {
                                let full_u = {
                                    let guard = st_ref.lock().unwrap();
                                    Arc::clone(&guard.full_units[&(rip, variant)])
                                };
                                match sub_ref(rip, variant, nv_mask, &full_u) {
                                    Ok(outcome) => {
                                        let arc_u = Arc::new(outcome.unit);
                                        let mut guard = st_ref.lock().unwrap();
                                        guard.active_non_spec -= 1;
                                        if outcome.projected {
                                            guard.proj_hits += 1;
                                            guard.proj_sum_ms += outcome.proj_ms;
                                        } else {
                                            guard.proj_fallbacks += 1;
                                            guard.proj_sum_ms += outcome.proj_ms;
                                            guard.fallback_sum_ms += outcome.fallback_ms;
                                            if outcome.cache_hit {
                                                guard.cache_hits += 1;
                                            } else {
                                                guard.cache_misses += 1;
                                            }
                                            guard.module_timings.push((
                                                outcome.label,
                                                outcome.proj_ms + outcome.fallback_ms,
                                            ));
                                        }
                                        guard
                                            .completed_units
                                            .insert((rip, variant, nv_mask), Arc::clone(&arc_u));
                                        enqueue_stubs(&mut guard, &arc_u);
                                        cv_ref.notify_all();
                                    }
                                    Err(err) => {
                                        let mut guard = st_ref.lock().unwrap();
                                        guard.active_non_spec -= 1;
                                        if guard.first_err.is_none() {
                                            guard.first_err = Some(err);
                                        }
                                        cv_ref.notify_all();
                                        return;
                                    }
                                }
                            }
                        }
                    }
                })
                .map_err(|e| format!("spawn {worker_prefix} worker {wi}: {e}"))?;
            handles.push(h);
        }
        for h in handles {
            h.join()
                .map_err(|_| format!("{worker_prefix} worker panicked"))?;
        }
        Ok(())
    })?;

    let final_state = state.into_inner().unwrap();
    if let Some(err) = final_state.first_err {
        return Err(err);
    }
    let root = final_state
        .root_result
        .ok_or_else(|| format!("{tag}: scheduler finished without root result"))?;

    let demanded_mvs: HashSet<(u64, usize)> = final_state
        .demanded_keys
        .iter()
        .map(|&(r, v, _)| (r, v))
        .collect();
    let speculative_unused = final_state
        .full_units
        .keys()
        .filter(|mv| !demanded_mvs.contains(*mv))
        .count();

    if final_state.completed_units.len() != final_state.demanded_keys.len() {
        return Err(format!(
            "{tag}: scheduler incomplete ({} completed vs {} demanded)",
            final_state.completed_units.len(),
            final_state.demanded_keys.len()
        ));
    }

    let mut module_units: Vec<CompositionalUnitCert> = final_state
        .completed_units
        .into_values()
        .map(|arc_u| Arc::try_unwrap(arc_u).unwrap_or_else(|a| (*a).clone()))
        .collect();
    module_units.sort_by_key(|u| u.key);

    let stats = PhaseStats {
        tag,
        root_ms: root.elapsed_ms,
        root_cache_hit: root.cache_hit,
        pool_wall_ms: t_pool.elapsed().as_millis(),
        full_units: final_state.full_units_done,
        full_sum_ms: final_state.full_sum_ms,
        proj_hits: final_state.proj_hits,
        proj_sum_ms: final_state.proj_sum_ms,
        proj_fallbacks: final_state.proj_fallbacks,
        fallback_sum_ms: final_state.fallback_sum_ms,
        cache_hits: final_state.cache_hits,
        cache_misses: final_state.cache_misses,
        speculative_unused,
        merge_prep_ms: 0,
        check_bundle_ms: 0,
        module_timings: final_state.module_timings,
    };

    Ok(SchedulerResult {
        root,
        module_units,
        stats,
    })
}

// ============================================================================
// Partial Module Check + Global Compositional Bundle Merge
// ============================================================================

fn func_stack_frame_len(func: &OwnedFuncCert, fi: usize) -> Result<u64, String> {
    let Some(reg0) = func.regions.first() else {
        return Err(format!(
            "func[{fi}] `{}` missing StackFrame region",
            func.name
        ));
    };
    if reg0.kind != RegionKind::StackFrame {
        return Err(format!(
            "func[{fi}] `{}` regions[0] is {:?}, expected StackFrame",
            func.name, reg0.kind
        ));
    }
    match func.func_nodes.get(reg0.len_node as usize) {
        Some(&SymNode::Const(sl)) => Ok(sl),
        other => Err(format!(
            "func[{fi}] `{}` has non-constant StackFrame length {other:?}",
            func.name
        )),
    }
}

fn func_own_stack_used(func: &OwnedFuncCert, frame_len: u64) -> u64 {
    let mut own_used: u64 = 0;
    let mut account_mem = |mc: &MemAccessCert, is_src: bool| {
        if mc.region_idx == 0 {
            match mc.const_off {
                Some(off) => {
                    own_used = own_used.max(frame_len.saturating_sub(off as u64));
                }
                None => {
                    // `X86Inst::Lea` encodes its address calculation in `hint.mem_src` with
                    // `region_idx: 0, const_off: None, bound_step: None, off_add_node: 0` and
                    // performs NO memory access. Every real `const_off: None` memory access
                    // verified by `check_mem_access_in_bounds` carries `bound_step: Some(_)`.
                    if is_src
                        && mc.bound_step.is_none()
                        && mc.off_add_node == 0
                        && mc.off_node == 0
                        && mc.wb_add_node == 0
                    {
                        return;
                    }
                    // Conservative fallback: symbolic offset into StackFrame may touch the bottom.
                    own_used = frame_len;
                }
            }
        }
    };
    for blk in &func.blocks {
        for hint in &blk.inst_hints {
            if let Some(ref mc) = hint.mem_src {
                account_mem(mc, true);
            }
            if let Some(ref mc) = hint.mem_dst {
                account_mem(mc, false);
            }
        }
        if let OwnedTermCert::Call(cc) = &blk.term {
            account_mem(&cc.push_mem, false);
        }
    }
    own_used
}

fn compute_dag_stack_bytes(
    funcs: &[OwnedFuncCert],
    irq_idx: Option<usize>,
    stub_budgets: &HashMap<u16, u64>,
) -> Result<(u64, Vec<(String, u64)>), String> {
    if funcs.is_empty() {
        return Err("empty certified bundle".to_string());
    }
    let n = funcs.len();
    let mut frame_lens: Vec<Option<u64>> = vec![None; n];
    let mut own_useds: Vec<u64> = vec![0; n];
    for (fi, f) in funcs.iter().enumerate() {
        if irq_idx == Some(fi)
            || f.isr_frame_region.is_some()
            || stub_budgets.contains_key(&(fi as u16))
        {
            continue;
        }
        let fl = func_stack_frame_len(f, fi)?;
        own_useds[fi] = func_own_stack_used(f, fl);
        frame_lens[fi] = Some(fl);
    }

    let mut memo: Vec<Option<(u64, Vec<(String, u64)>)>> = vec![None; n];
    let mut visiting: Vec<bool> = vec![false; n];

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        fi: usize,
        funcs: &[OwnedFuncCert],
        irq_idx: Option<usize>,
        stub_budgets: &HashMap<u16, u64>,
        frame_lens: &[Option<u64>],
        own_useds: &[u64],
        memo: &mut [Option<(u64, Vec<(String, u64)>)>],
        visiting: &mut [bool],
    ) -> Result<(u64, Vec<(String, u64)>), String> {
        if let Some(res) = &memo[fi] {
            return Ok(res.clone());
        }
        if visiting[fi] {
            return Err(format!(
                "call-graph cycle detected at func[{fi}] `{}`",
                funcs[fi].name
            ));
        }
        if let Some(&budget) = stub_budgets.get(&(fi as u16)) {
            let res = (budget, vec![(funcs[fi].name.clone(), budget)]);
            memo[fi] = Some(res.clone());
            return Ok(res);
        }
        if irq_idx == Some(fi) || funcs[fi].isr_frame_region.is_some() {
            return Err(format!(
                "non-IRQ Call targets ISR func[{fi}] `{}`",
                funcs[fi].name
            ));
        }
        let frame_len = frame_lens[fi].ok_or_else(|| {
            format!(
                "missing StackFrame length for func[{fi}] `{}`",
                funcs[fi].name
            )
        })?;
        visiting[fi] = true;

        let own = own_useds[fi];
        let mut best_total = own;
        let mut best_path = vec![(funcs[fi].name.clone(), own)];

        for blk in &funcs[fi].blocks {
            if let OwnedTermCert::Call(cc) = &blk.term {
                let ci = cc.callee_idx as usize;
                if ci >= funcs.len() {
                    visiting[fi] = false;
                    return Err(format!(
                        "dangling callee_idx {ci} in func[{fi}] `{}`",
                        funcs[fi].name
                    ));
                }
                let caller_at_call = if cc.push_mem.region_idx == 0 {
                    match cc.push_mem.const_off {
                        Some(push_off) => frame_len.saturating_sub(push_off as u64),
                        None => frame_len,
                    }
                } else {
                    frame_len
                };
                let (callee_total, callee_path) = dfs(
                    ci,
                    funcs,
                    irq_idx,
                    stub_budgets,
                    frame_lens,
                    own_useds,
                    memo,
                    visiting,
                )?;
                let cand_total = caller_at_call.saturating_add(callee_total);
                if cand_total > best_total {
                    best_total = cand_total;
                    let mut path = Vec::with_capacity(1 + callee_path.len());
                    path.push((funcs[fi].name.clone(), caller_at_call));
                    path.extend(callee_path);
                    best_path = path;
                }
            }
        }

        visiting[fi] = false;
        let res = (best_total, best_path);
        memo[fi] = Some(res.clone());
        Ok(res)
    }

    dfs(
        0,
        funcs,
        irq_idx,
        stub_budgets,
        &frame_lens,
        &own_useds,
        &mut memo,
        &mut visiting,
    )
}

/// Compute exact worst-case steady-state stack bytes and critical call path over a frozen-verified
/// `CertBundle` (`funcs` returned by `merge_compositional_safety_bundle`), including the 8-byte root
/// return slot and 56-byte IRQ/ISR frame (`<= 8 B` alignment + 40 B hardware frame + 8 B ISR push).
pub fn compute_certified_bundle_max_stack_bytes(
    funcs: &[OwnedFuncCert],
    irq_idx: usize,
) -> Result<(u64, Vec<(String, u64)>), String> {
    if irq_idx >= funcs.len() {
        return Err(format!(
            "irq_idx {irq_idx} out of bounds for bundle len {}",
            funcs.len()
        ));
    }
    let (dag_used, critical_path) = compute_dag_stack_bytes(funcs, Some(irq_idx), &HashMap::new())?;
    let max_stack = 8u64.saturating_add(dag_used).saturating_add(56);
    Ok((max_stack, critical_path))
}

/// Compute an upper bound on stack bytes observed inside `root_cert` (own frame + direct boundary
/// calls from `root_cert` using its own `StackFrame` length).
fn compute_observed_stack_bytes(
    root_cert: &OwnedFuncCert,
    boundary_calls: &[BoundaryCallEdge],
    declared_budget: u32,
) -> u32 {
    let mut observed = func_own_stack_used(root_cert, declared_budget as u64) as u32;
    for edge in boundary_calls {
        if edge.caller_name == root_cert.name && edge.caller_stack_len == declared_budget {
            let used_at_site = edge
                .caller_stack_len
                .saturating_sub(edge.call_stack_headroom)
                .saturating_add(edge.callee_max_stack_bytes);
            observed = observed.max(used_at_site);
        }
    }
    observed
}

/// Package a `BundleBuilder` + certified root into a `CompositionalUnitCert`, verifying the
/// partial bundle through frozen `uws_x86_ct::symbolic::bundle::check_block_cert_mode`.
pub fn finalize_compositional_unit(
    pe: &PeSections,
    builder: BundleBuilder<'_>,
    root_cert: OwnedFuncCert,
    unit_key: (u64, usize, u16),
    declared_spec: Option<DeclaredFnSpec>,
) -> Result<(CompositionalUnitCert, usize, usize), String> {
    let (unit, total_blocks, internal_count, _) =
        finalize_compositional_unit_with_stack(pe, builder, root_cert, unit_key, declared_spec)?;
    Ok((unit, total_blocks, internal_count))
}

fn finalize_compositional_unit_with_stack(
    pe: &PeSections,
    builder: BundleBuilder<'_>,
    root_cert: OwnedFuncCert,
    unit_key: (u64, usize, u16),
    declared_spec: Option<DeclaredFnSpec>,
) -> Result<(CompositionalUnitCert, usize, usize, u32), String> {
    finalize_compositional_unit_inner(pe, builder, root_cert, None, unit_key, declared_spec)
}

fn finalize_compositional_unit_inner(
    pe: &PeSections,
    builder: BundleBuilder<'_>,
    root_cert: OwnedFuncCert,
    m3: Option<(OwnedFuncReleaseCert, &[ReleasePointSpec])>,
    unit_key: (u64, usize, u16),
    declared_spec: Option<DeclaredFnSpec>,
) -> Result<(CompositionalUnitCert, usize, usize, u32), String> {
    let m2_stack_top = builder
        .m2
        .as_ref()
        .map(|m| m.stack_top)
        .or_else(|| builder.m2_contracts.as_ref().map(|t| t.stack_top));
    let boundary_calls = dedup_boundary_calls(&builder.boundary_calls);
    let (stub_targets, stub_indices, stub_specs) = compute_stub_mapping(&builder, &root_cert);

    let (mut partial_funcs, mut partial_m3_funcs, local_isr_idx) = match m3 {
        Some((root_m3, rps)) => {
            let (pf, pm3, isr) = builder.finalize_secrecy_bundle(root_cert, root_m3);
            let wf_stub_owned: Vec<Option<(OwnedFuncCert, OwnedFuncReleaseCert)>> = (0..pf.len())
                .map(|i| {
                    stub_specs.get(&(i as u16)).map(|sp| {
                        (
                            sp.to_wf_stub_cert_for_partial_check(),
                            sp.to_wf_stub_release_cert_for_partial_check(),
                        )
                    })
                })
                .collect();
            let wf_stub_refs: Vec<Option<(&OwnedFuncCert, &OwnedFuncReleaseCert)>> = wf_stub_owned
                .iter()
                .map(|o| o.as_ref().map(|(f, m)| (f, m)))
                .collect();
            check_partial_secrecy_bundle(
                pe.code_base,
                &pe.code,
                pe.rdata_base,
                &pe.rdata,
                rps,
                &pf,
                &pm3,
                &stub_indices,
                &wf_stub_refs,
            )?;
            (pf, Some(pm3), isr)
        }
        None => {
            let (mut pf, isr) = builder.finalize_safety_bundle(root_cert);
            for (idx, func) in pf.iter_mut().enumerate() {
                let fi = idx as u16;
                if stub_indices.contains(&fi) || isr == Some(fi) {
                    continue;
                }
                ensure_safety_rsp_bounds_in_func(pe, func)?;
                if let Some(stack_top) = m2_stack_top {
                    ensure_safety_func_stack_steps(func, stack_top)?;
                }
            }
            check_partial_module_bundle(pe, &pf, &stub_indices, &stub_specs, m2_stack_top)?;
            (pf, None, isr)
        }
    };

    let stub_budgets: HashMap<u16, u64> = stub_specs
        .iter()
        .map(|(&idx, sp)| (idx, sp.max_stack_bytes as u64))
        .collect();
    let (unit_observed_u64, _) = compute_dag_stack_bytes(
        &partial_funcs,
        local_isr_idx.map(|i| i as usize),
        &stub_budgets,
    )?;

    let mut f_iter = partial_funcs.drain(..).enumerate();
    let (_, final_root) = f_iter.next().ok_or("empty partial bundle")?;
    let mut m_iter = partial_m3_funcs.as_mut().map(|v| v.drain(..));
    let m3_root_cert = m_iter
        .as_mut()
        .map(|it| it.next().ok_or("empty partial M3 m3_funcs bundle"))
        .transpose()?;
    let mut internal_callees: HashMap<u16, OwnedFuncCert> = HashMap::new();
    let mut m3_internal_callees: HashMap<u16, OwnedFuncReleaseCert> = HashMap::new();
    let mut total_blocks = final_root.blocks.len();
    for (idx, func) in f_iter {
        let fi = idx as u16;
        let m3_func = m_iter.as_mut().and_then(|it| it.next());
        if stub_indices.contains(&fi) || local_isr_idx == Some(fi) {
            continue;
        }
        total_blocks += func.blocks.len();
        internal_callees.insert(fi, func);
        if let Some(mf) = m3_func {
            m3_internal_callees.insert(fi, mf);
        }
    }
    let internal_count = internal_callees.len();
    let unit = CompositionalUnitCert {
        key: unit_key,
        name: final_root.name.clone(),
        root_cert: final_root,
        internal_callees,
        stub_targets,
        local_isr_idx,
        boundary_calls,
        declared_spec,
        m3_root_cert,
        m3_internal_callees,
    };
    Ok((unit, total_blocks, internal_count, unit_observed_u64 as u32))
}

fn dedup_boundary_calls(raw: &[BoundaryCallEdge]) -> Vec<BoundaryCallEdge> {
    let mut boundary_calls: Vec<BoundaryCallEdge> = Vec::new();
    for edge in raw {
        if let Some(existing) = boundary_calls.iter_mut().find(|e| {
            e.caller_name == edge.caller_name
                && e.callee_id == edge.callee_id
                && e.callee_rip == edge.callee_rip
                && e.spec_variant == edge.spec_variant
                && e.nonvol_mask == edge.nonvol_mask
        }) {
            existing.call_stack_headroom =
                existing.call_stack_headroom.min(edge.call_stack_headroom);
        } else {
            boundary_calls.push(edge.clone());
        }
    }
    boundary_calls
}

fn compute_stub_mapping(
    builder: &BundleBuilder<'_>,
    root_cert: &OwnedFuncCert,
) -> (
    HashMap<u16, (u64, usize, u16)>,
    HashSet<u16>,
    HashMap<u16, DeclaredFnSpec>,
) {
    let contracts_opt = builder.m2_contracts.as_ref();
    let old_stub_by_post_idx: HashMap<usize, (u64, usize, u16)> = builder
        .contract_stub_indices
        .iter()
        .map(|(&k, &idx)| (idx, k))
        .collect();
    let old_isr_idx = builder.m2.as_ref().map(|m| m.isr_postorder_idx);
    let n_callees = builder.postorder_callees.len();
    let mut reachable = vec![false; n_callees];
    if let Some(ii) = old_isr_idx {
        if ii < n_callees {
            reachable[ii] = true;
        }
    }
    let mark_block = |b: &OwnedBlockCert, reachable: &mut [bool]| match &b.term {
        OwnedTermCert::Call(cc) => {
            reachable[cc.callee_idx as usize] = true;
        }
        OwnedTermCert::Hlt(hc) => {
            if let Some(ref ic) = hc.irq {
                reachable[ic.isr_idx as usize] = true;
            }
        }
        _ => {}
    };
    for b in &root_cert.blocks {
        mark_block(b, &mut reachable);
    }
    for idx in (0..n_callees).rev() {
        if reachable[idx] {
            for b in &builder.postorder_callees[idx].base.blocks {
                mark_block(b, &mut reachable);
            }
        }
    }
    let mut final_idx_map = vec![0u16; n_callees];
    let mut next_final = 1u16;
    for idx in (0..n_callees).rev() {
        if reachable[idx] {
            final_idx_map[idx] = next_final;
            next_final += 1;
        }
    }
    let mut stub_targets: HashMap<u16, (u64, usize, u16)> = HashMap::new();
    let mut stub_indices: HashSet<u16> = HashSet::new();
    let mut stub_specs: HashMap<u16, DeclaredFnSpec> = HashMap::new();
    for (&old_idx, &(rip, variant, nv_mask)) in &old_stub_by_post_idx {
        if old_idx < n_callees && reachable[old_idx] {
            let new_idx = final_idx_map[old_idx];
            stub_targets.insert(new_idx, (rip, variant, nv_mask));
            stub_indices.insert(new_idx);
            if let Some(tbl) = contracts_opt {
                if let Some(c) = tbl.lookup_by_rip(rip) {
                    if let Some(s) = c.spec_variant(variant) {
                        stub_specs.insert(new_idx, s.project_nonvol_mask(nv_mask));
                    }
                }
            }
        }
    }
    (stub_targets, stub_indices, stub_specs)
}

fn finalize_compositional_secrecy_unit(
    pe: &PeSections,
    builder: BundleBuilder<'_>,
    root_cert: OwnedFuncCert,
    root_m3_cert: OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    unit_key: (u64, usize, u16),
    declared_spec: Option<DeclaredFnSpec>,
) -> Result<(CompositionalUnitCert, usize, usize, u32), String> {
    finalize_compositional_unit_inner(
        pe,
        builder,
        root_cert,
        Some((root_m3_cert, rps)),
        unit_key,
        declared_spec,
    )
}

/// Merge independently certified compositional units (`root_unit` + `module_units` + `isr_cert`)
/// into a single `CertBundle` with ZERO opaque stubs, check global call-graph acyclicity and
/// 512 KiB stack bounds, and verify the complete merged bundle with frozen `check_m2_bundle`!
pub fn merge_compositional_safety_bundle(
    pe: &PeSections,
    layout: &OwnedSteadyStateLayout,
    root_unit: CompositionalUnitCert,
    module_units: Vec<CompositionalUnitCert>,
    isr_cert: OwnedFuncCert,
) -> Result<(Vec<OwnedFuncCert>, Option<u16>), String> {
    let (merged, irq, _, _) =
        merge_compositional_safety_bundle_timed(pe, layout, root_unit, module_units, isr_cert)?;
    Ok((merged, irq))
}

fn merge_compositional_safety_bundle_timed(
    pe: &PeSections,
    layout: &OwnedSteadyStateLayout,
    root_unit: CompositionalUnitCert,
    module_units: Vec<CompositionalUnitCert>,
    isr_cert: OwnedFuncCert,
) -> Result<(Vec<OwnedFuncCert>, Option<u16>, u128, u128), String> {
    let t_merge = Instant::now();
    // Assign a global node ID to every real `OwnedFuncCert`:
    //   0             = root (`root_unit.root_cert`)
    //   1..           = module roots + internal helpers of every unit
    //   last          = `isr_cert`
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum GlobalKey {
        Root,
        ModuleRoot(u64, usize, u16),
        Internal(usize, u16),
        Isr,
    }

    let mut all_units: Vec<CompositionalUnitCert> = Vec::with_capacity(1 + module_units.len());
    all_units.push(root_unit);
    all_units.extend(module_units);

    let mut nodes: Vec<OwnedFuncCert> = Vec::new();
    let mut key_to_gid: HashMap<GlobalKey, usize> = HashMap::new();
    let mut module_specs: HashMap<(u64, usize, u16), DeclaredFnSpec> = HashMap::new();

    // Register unit roots first.
    for (ui, u) in all_units.iter().enumerate() {
        let gkey = if ui == 0 {
            GlobalKey::Root
        } else {
            GlobalKey::ModuleRoot(u.key.0, u.key.1, u.key.2)
        };
        if key_to_gid.contains_key(&gkey) {
            return Err(format!(
                "duplicate compositional module unit for ({:#x}, variant={}, nv={:#x})",
                u.key.0, u.key.1, u.key.2
            ));
        }
        let gid = nodes.len();
        key_to_gid.insert(gkey, gid);
        nodes.push(u.root_cert.clone());
        if ui > 0 {
            if let Some(ref sp) = u.declared_spec {
                sp.matches_func_cert_spec(&u.root_cert).map_err(|e| {
                    format!(
                        "compositional merge spec mismatch for `{}` ({:#x}): {e}",
                        u.name, u.key.0
                    )
                })?;
                module_specs.insert(u.key, sp.clone());
            }
        }
    }

    // Register internal non-boundary callees for each unit.
    for (ui, u) in all_units.iter().enumerate() {
        let mut local_ids: Vec<u16> = u.internal_callees.keys().copied().collect();
        local_ids.sort_unstable();
        for lid in local_ids {
            let gid = nodes.len();
            key_to_gid.insert(GlobalKey::Internal(ui, lid), gid);
            nodes.push(u.internal_callees[&lid].clone());
        }
    }

    // Register ISR.
    let isr_gid = nodes.len();
    key_to_gid.insert(GlobalKey::Isr, isr_gid);
    nodes.push(isr_cert);

    // Map each unit's local indices to global node IDs and collect directed edges.
    let n_nodes = nodes.len();
    if n_nodes > (u16::MAX as usize) {
        return Err(format!(
            "compositional merge: {n_nodes} merged functions exceed u16::MAX index limit"
        ));
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_nodes];

    let resolve_local = |ui: usize, local_idx: u16| -> Result<usize, String> {
        let u = &all_units[ui];
        if local_idx == 0 {
            return Ok(if ui == 0 {
                key_to_gid[&GlobalKey::Root]
            } else {
                key_to_gid[&GlobalKey::ModuleRoot(u.key.0, u.key.1, u.key.2)]
            });
        }
        if u.local_isr_idx == Some(local_idx) {
            return Ok(isr_gid);
        }
        if let Some(&(target_rip, variant, nv_mask)) = u.stub_targets.get(&local_idx) {
            let Some(&gid) = key_to_gid.get(&GlobalKey::ModuleRoot(target_rip, variant, nv_mask))
            else {
                return Err(format!(
                    "compositional merge: unit `{}` calls uncertified declared boundary ({target_rip:#x}, variant={variant}, nv={nv_mask:#x})",
                    u.name
                ));
            };
            return Ok(gid);
        }
        key_to_gid
            .get(&GlobalKey::Internal(ui, local_idx))
            .copied()
            .ok_or_else(|| {
                format!(
                    "compositional merge: dangling local callee_idx {local_idx} in unit `{}`",
                    u.name
                )
            })
    };

    // Rewrite every block's `callee_idx` / `isr_idx` temporarily to `gid` and record edges.
    for (ui, u) in all_units.iter().enumerate() {
        let mut local_to_gid: Vec<(u16, usize)> = Vec::new();
        local_to_gid.push((0, resolve_local(ui, 0)?));
        for &lid in u.internal_callees.keys() {
            local_to_gid.push((lid, resolve_local(ui, lid)?));
        }
        for (_, gid) in local_to_gid {
            for blk in &mut nodes[gid].blocks {
                match &mut blk.term {
                    OwnedTermCert::Call(cc) => {
                        let dst_gid = resolve_local(ui, cc.callee_idx)?;
                        cc.callee_idx = dst_gid as u16;
                        if !adj[gid].contains(&dst_gid) {
                            adj[gid].push(dst_gid);
                        }
                    }
                    OwnedTermCert::Hlt(hc) => {
                        if let Some(ref mut ic) = hc.irq {
                            let dst_gid = resolve_local(ui, ic.isr_idx)?;
                            ic.isr_idx = dst_gid as u16;
                            if !adj[gid].contains(&dst_gid) {
                                adj[gid].push(dst_gid);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    // Reachability from root (gid 0) + always retain `isr_gid`.
    let mut reachable = vec![false; n_nodes];
    let mut bfs = VecDeque::new();
    reachable[0] = true;
    bfs.push_back(0usize);
    while let Some(u) = bfs.pop_front() {
        for &v in &adj[u] {
            if !reachable[v] {
                reachable[v] = true;
                bfs.push_back(v);
            }
        }
    }
    reachable[isr_gid] = true;

    // Kahn's topological sort over reachable nodes -> guarantees `caller_pos < callee_pos`
    // and fails closed on ANY cycle!
    let mut indeg = vec![0usize; n_nodes];
    for u in 0..n_nodes {
        if !reachable[u] {
            continue;
        }
        for &v in &adj[u] {
            if reachable[v] {
                indeg[v] += 1;
            }
        }
    }
    if indeg[0] != 0 {
        return Err("compositional merge: global call graph has a cycle back to root".to_string());
    }
    let mut q: VecDeque<usize> = VecDeque::new();
    q.push_back(0);
    for u in 1..n_nodes {
        if reachable[u] && u != isr_gid && indeg[u] == 0 {
            q.push_back(u);
        }
    }
    let mut topo: Vec<usize> = Vec::new();
    while let Some(u) = q.pop_front() {
        topo.push(u);
        for &v in &adj[u] {
            if reachable[v] {
                indeg[v] -= 1;
                if indeg[v] == 0 && v != isr_gid {
                    q.push_back(v);
                }
            }
        }
    }
    if indeg[isr_gid] != 0 {
        return Err("compositional merge: cycle involving ISR".to_string());
    }
    topo.push(isr_gid);

    let reachable_count = reachable.iter().filter(|&&r| r).count();
    if topo.len() != reachable_count {
        return Err(format!(
            "compositional merge: global call graph is cyclic (sorted {} of {} reachable functions)",
            topo.len(),
            reachable_count
        ));
    }
    assert_eq!(topo[0], 0, "root must occupy index 0 in merged M2 bundle");

    let mut gid_to_final = vec![0u16; n_nodes];
    for (final_pos, &gid) in topo.iter().enumerate() {
        gid_to_final[gid] = final_pos as u16;
    }

    let mut merged: Vec<OwnedFuncCert> = Vec::with_capacity(topo.len());
    for &gid in &topo {
        let mut f = nodes[gid].clone();
        for blk in &mut f.blocks {
            match &mut blk.term {
                OwnedTermCert::Call(cc) => {
                    cc.callee_idx = gid_to_final[cc.callee_idx as usize];
                }
                OwnedTermCert::Hlt(hc) => {
                    if let Some(ref mut ic) = hc.irq {
                        ic.isr_idx = gid_to_final[ic.isr_idx as usize];
                    }
                }
                _ => {}
            }
        }
        merged.push(f);
    }
    let final_isr_idx = Some(gid_to_final[isr_gid]);

    // Global 512 KiB stack bound + M2 func stack-proof sanity check across every function.
    let usable_stack = STEADY_STATE_STACK_BYTES - 128;
    for (fi, f) in merged.iter().enumerate() {
        check_safety_func_stack_ok_mirror(f, layout.stack_top)
            .map_err(|e| format!("compositional merge: func[{fi}] {e}"))?;
        if f.isr_frame_region.is_some() {
            continue;
        }
        let Some(&SymNode::Const(sl)) = f
            .regions
            .first()
            .and_then(|r| f.func_nodes.get(r.len_node as usize))
        else {
            return Err(format!(
                "compositional merge: func[{fi}] `{}` has non-constant stack length",
                f.name
            ));
        };
        if sl > usable_stack {
            return Err(format!(
                "compositional merge: func[{fi}] `{}` stack frame {sl} B exceeds 512 KiB M2 bound ({usable_stack} B)",
                f.name
            ));
        }
        for (bi, blk) in f.blocks.iter().enumerate() {
            if let OwnedTermCert::Call(cc) = &blk.term {
                if merged
                    .get(cc.callee_idx as usize)
                    .is_some_and(|c| c.isr_frame_region.is_some())
                {
                    return Err(format!(
                        "compositional merge: func[{fi}] `{}` block[{bi}] @ {:#x} calls ISR func[{}]",
                        f.name, blk.entry_core.rip, cc.callee_idx
                    ));
                }
            }
        }
    }

    let merge_prep_ms = t_merge.elapsed().as_millis();
    // Final frozen Verus-verified `check_m2_bundle` check!
    let t_check = Instant::now();
    if !check_owned_safety_bundle(
        pe.code_base,
        &pe.code,
        pe.rdata_base,
        &pe.rdata,
        layout,
        &merged,
        final_isr_idx,
    ) {
        let diag = diagnose_safety_bundle_failure(pe, layout, &merged, final_isr_idx);
        return Err(format!(
            "frozen `check_m2_bundle` REJECTED merged compositional bundle: {diag}"
        ));
    }
    let check_bundle_ms = t_check.elapsed().as_millis();

    let _ = module_specs;
    Ok((merged, final_isr_idx, merge_prep_ms, check_bundle_ms))
}

fn toposort_compositional_graph(
    n_nodes: usize,
    adj: &[Vec<usize>],
    isr_gid: usize,
    tag: &str,
) -> Result<Vec<usize>, String> {
    let mut reachable = vec![false; n_nodes];
    let mut bfs = VecDeque::new();
    reachable[0] = true;
    bfs.push_back(0usize);
    while let Some(u) = bfs.pop_front() {
        for &v in &adj[u] {
            if !reachable[v] {
                reachable[v] = true;
                bfs.push_back(v);
            }
        }
    }
    reachable[isr_gid] = true;

    let mut indeg = vec![0usize; n_nodes];
    for u in 0..n_nodes {
        if !reachable[u] {
            continue;
        }
        for &v in &adj[u] {
            if reachable[v] {
                indeg[v] += 1;
            }
        }
    }
    if indeg[0] != 0 {
        return Err(format!("{tag}: global call graph has a cycle back to root"));
    }
    let mut q: VecDeque<usize> = VecDeque::new();
    q.push_back(0);
    for u in 1..n_nodes {
        if reachable[u] && u != isr_gid && indeg[u] == 0 {
            q.push_back(u);
        }
    }
    let mut topo: Vec<usize> = Vec::new();
    while let Some(u) = q.pop_front() {
        topo.push(u);
        for &v in &adj[u] {
            if reachable[v] {
                indeg[v] -= 1;
                if indeg[v] == 0 && v != isr_gid {
                    q.push_back(v);
                }
            }
        }
    }
    if indeg[isr_gid] != 0 {
        return Err(format!("{tag}: cycle involving ISR"));
    }
    topo.push(isr_gid);

    let reachable_count = reachable.iter().filter(|&&r| r).count();
    if topo.len() != reachable_count {
        return Err(format!(
            "{tag}: global call graph is cyclic (sorted {} of {} reachable functions)",
            topo.len(),
            reachable_count
        ));
    }
    assert_eq!(topo[0], 0, "root must occupy index 0 in merged bundle");
    Ok(topo)
}

/// Merge independently certified M3 compositional units (`root_unit` + `module_units` + `isr_cert`)
/// into a unified pair `(funcs, m3_funcs)` with ZERO opaque stubs, check global call-graph acyclicity,
/// and verify the complete bundle with frozen `uws_x86_ct::symbolic::secrecy::check_m3_bundle`.
pub fn merge_compositional_secrecy_bundle(
    pe: &PeSections,
    layout: &OwnedSteadyStateLayout,
    rps: &[ReleasePointSpec],
    root_unit: CompositionalUnitCert,
    module_units: Vec<CompositionalUnitCert>,
    isr_cert: OwnedFuncCert,
    isr_m3_cert: OwnedFuncReleaseCert,
) -> Result<(Vec<OwnedFuncCert>, Vec<OwnedFuncReleaseCert>, Option<u16>), String> {
    let (merged, merged_m3, irq, _, _) = merge_compositional_secrecy_bundle_timed(
        pe,
        layout,
        rps,
        root_unit,
        module_units,
        isr_cert,
        isr_m3_cert,
    )?;
    Ok((merged, merged_m3, irq))
}

fn merge_compositional_secrecy_bundle_timed(
    pe: &PeSections,
    layout: &OwnedSteadyStateLayout,
    rps: &[ReleasePointSpec],
    root_unit: CompositionalUnitCert,
    module_units: Vec<CompositionalUnitCert>,
    isr_cert: OwnedFuncCert,
    isr_m3_cert: OwnedFuncReleaseCert,
) -> Result<
    (
        Vec<OwnedFuncCert>,
        Vec<OwnedFuncReleaseCert>,
        Option<u16>,
        u128,
        u128,
    ),
    String,
> {
    let t_merge = Instant::now();
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum GlobalKey {
        Root,
        ModuleRoot(u64, usize, u16),
        Internal(usize, u16),
        Isr,
    }

    let mut all_units: Vec<CompositionalUnitCert> = Vec::with_capacity(1 + module_units.len());
    all_units.push(root_unit);
    all_units.extend(module_units);

    let mut nodes: Vec<OwnedFuncCert> = Vec::new();
    let mut m3_nodes: Vec<OwnedFuncReleaseCert> = Vec::new();
    let mut key_to_gid: HashMap<GlobalKey, usize> = HashMap::new();

    for (ui, u) in all_units.iter().enumerate() {
        let gkey = if ui == 0 {
            GlobalKey::Root
        } else {
            GlobalKey::ModuleRoot(u.key.0, u.key.1, u.key.2)
        };
        if key_to_gid.contains_key(&gkey) {
            return Err(format!(
                "duplicate compositional M3 module unit for ({:#x}, variant={}, nv={:#x})",
                u.key.0, u.key.1, u.key.2
            ));
        }
        let m3_root = u.m3_root_cert.clone().ok_or_else(|| {
            format!(
                "compositional M3 merge: unit `{}` missing m3_root_cert",
                u.name
            )
        })?;
        let gid = nodes.len();
        key_to_gid.insert(gkey, gid);
        nodes.push(u.root_cert.clone());
        m3_nodes.push(m3_root.clone());
        if ui > 0 {
            if let Some(ref sp) = u.declared_spec {
                sp.matches_func_cert_spec(&u.root_cert).map_err(|e| {
                    format!(
                        "compositional M3 merge spec mismatch for `{}` ({:#x}): {e}",
                        u.name, u.key.0
                    )
                })?;
                sp.matches_release_func_cert_spec(&m3_root).map_err(|e| {
                    format!(
                        "compositional M3 merge M3-spec mismatch for `{}` ({:#x}): {e}",
                        u.name, u.key.0
                    )
                })?;
            }
        }
    }

    for (ui, u) in all_units.iter().enumerate() {
        let mut local_ids: Vec<u16> = u.internal_callees.keys().copied().collect();
        local_ids.sort_unstable();
        for lid in local_ids {
            let m3_cal = u.m3_internal_callees.get(&lid).cloned().ok_or_else(|| {
                format!(
                    "compositional M3 merge: unit `{}` missing m3_internal_callees[{lid}]",
                    u.name
                )
            })?;
            let gid = nodes.len();
            key_to_gid.insert(GlobalKey::Internal(ui, lid), gid);
            nodes.push(u.internal_callees[&lid].clone());
            m3_nodes.push(m3_cal);
        }
    }

    let isr_gid = nodes.len();
    key_to_gid.insert(GlobalKey::Isr, isr_gid);
    nodes.push(isr_cert);
    m3_nodes.push(isr_m3_cert);

    let n_nodes = nodes.len();
    if n_nodes > (u16::MAX as usize) {
        return Err(format!(
            "compositional M3 merge: {n_nodes} merged functions exceed u16::MAX index limit"
        ));
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_nodes];
    let resolve_local = |ui: usize, local_idx: u16| -> Result<usize, String> {
        let u = &all_units[ui];
        if local_idx == 0 {
            return Ok(if ui == 0 {
                key_to_gid[&GlobalKey::Root]
            } else {
                key_to_gid[&GlobalKey::ModuleRoot(u.key.0, u.key.1, u.key.2)]
            });
        }
        if u.local_isr_idx == Some(local_idx) {
            return Ok(isr_gid);
        }
        if let Some(&(target_rip, variant, nv_mask)) = u.stub_targets.get(&local_idx) {
            let Some(&gid) = key_to_gid.get(&GlobalKey::ModuleRoot(target_rip, variant, nv_mask))
            else {
                return Err(format!(
                    "compositional M3 merge: unit `{}` calls uncertified declared boundary ({target_rip:#x}, variant={variant}, nv={nv_mask:#x})",
                    u.name
                ));
            };
            return Ok(gid);
        }
        key_to_gid
            .get(&GlobalKey::Internal(ui, local_idx))
            .copied()
            .ok_or_else(|| {
                format!(
                    "compositional M3 merge: dangling local callee_idx {local_idx} in unit `{}`",
                    u.name
                )
            })
    };

    for (ui, u) in all_units.iter().enumerate() {
        let mut local_to_gid: Vec<(u16, usize)> = Vec::new();
        local_to_gid.push((0, resolve_local(ui, 0)?));
        for &lid in u.internal_callees.keys() {
            local_to_gid.push((lid, resolve_local(ui, lid)?));
        }
        for (_, gid) in local_to_gid {
            for blk in &mut nodes[gid].blocks {
                match &mut blk.term {
                    OwnedTermCert::Call(cc) => {
                        let dst_gid = resolve_local(ui, cc.callee_idx)?;
                        cc.callee_idx = dst_gid as u16;
                        if !adj[gid].contains(&dst_gid) {
                            adj[gid].push(dst_gid);
                        }
                    }
                    OwnedTermCert::Hlt(hc) => {
                        if let Some(ref mut ic) = hc.irq {
                            let dst_gid = resolve_local(ui, ic.isr_idx)?;
                            ic.isr_idx = dst_gid as u16;
                            if !adj[gid].contains(&dst_gid) {
                                adj[gid].push(dst_gid);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let topo = toposort_compositional_graph(n_nodes, &adj, isr_gid, "compositional M3 merge")?;
    let mut gid_to_final = vec![0u16; n_nodes];
    for (final_pos, &gid) in topo.iter().enumerate() {
        gid_to_final[gid] = final_pos as u16;
    }

    let mut merged: Vec<OwnedFuncCert> = Vec::with_capacity(topo.len());
    let mut merged_m3: Vec<OwnedFuncReleaseCert> = Vec::with_capacity(topo.len());
    for &gid in &topo {
        let mut f = nodes[gid].clone();
        for blk in &mut f.blocks {
            match &mut blk.term {
                OwnedTermCert::Call(cc) => {
                    cc.callee_idx = gid_to_final[cc.callee_idx as usize];
                }
                OwnedTermCert::Hlt(hc) => {
                    if let Some(ref mut ic) = hc.irq {
                        ic.isr_idx = gid_to_final[ic.isr_idx as usize];
                    }
                }
                _ => {}
            }
        }
        merged.push(f);
        merged_m3.push(m3_nodes[gid].clone());
    }
    let final_isr_idx = Some(gid_to_final[isr_gid]);

    let usable_stack = STEADY_STATE_STACK_BYTES - 128;
    for (fi, f) in merged.iter().enumerate() {
        if f.isr_frame_region.is_some() {
            continue;
        }
        let Some(&SymNode::Const(sl)) = f
            .regions
            .first()
            .and_then(|r| f.func_nodes.get(r.len_node as usize))
        else {
            return Err(format!(
                "compositional M3 merge: func[{fi}] `{}` has non-constant stack length",
                f.name
            ));
        };
        if sl > usable_stack {
            return Err(format!(
                "compositional M3 merge: func[{fi}] `{}` stack frame {sl} B exceeds {usable_stack} B",
                f.name
            ));
        }
        for (bi, blk) in f.blocks.iter().enumerate() {
            if let OwnedTermCert::Call(cc) = &blk.term {
                if merged
                    .get(cc.callee_idx as usize)
                    .is_some_and(|c| c.isr_frame_region.is_some())
                {
                    return Err(format!(
                        "compositional M3 merge: func[{fi}] `{}` block[{bi}] @ {:#x} calls ISR func[{}]",
                        f.name, blk.entry_core.rip, cc.callee_idx
                    ));
                }
            }
        }
    }

    let merge_prep_ms = t_merge.elapsed().as_millis();
    let t_check = Instant::now();
    if !check_owned_secrecy_bundle(
        pe.code_base,
        &pe.code,
        pe.rdata_base,
        &pe.rdata,
        layout,
        rps,
        &merged,
        &merged_m3,
        final_isr_idx,
    ) {
        let diag = diagnose_owned_secrecy_bundle(
            pe.code_base,
            &pe.code,
            pe.rdata_base,
            &pe.rdata,
            layout,
            rps,
            &merged,
            &merged_m3,
            final_isr_idx,
        );
        return Err(format!(
            "frozen `check_m3_bundle` REJECTED merged compositional bundle: {diag}"
        ));
    }
    let check_bundle_ms = t_check.elapsed().as_millis();

    Ok((
        merged,
        merged_m3,
        final_isr_idx,
        merge_prep_ms,
        check_bundle_ms,
    ))
}

fn diagnose_safety_bundle_failure(
    pe: &PeSections,
    layout: &OwnedSteadyStateLayout,
    merged: &[OwnedFuncCert],
    final_isr_idx: Option<u16>,
) -> String {
    use uws_x86_ct::symbolic::bundle::check_symbolic_bundle;
    use uws_x86_ct::symbolic::cert::CertBundle;
    let block_vecs: Vec<Vec<BlockCert<'_>>> = merged
        .iter()
        .map(|f| f.blocks.iter().map(OwnedBlockCert::as_ref).collect())
        .collect();
    let func_refs: Vec<FuncCert<'_>> = merged
        .iter()
        .zip(block_vecs.iter())
        .map(|(f, blks)| FuncCert {
            entry_rip: f.entry_rip,
            expected_irq_rip: f.expected_irq_rip,
            isr_frame_region: f.isr_frame_region,
            num_func_vars: f.num_func_vars,
            num_exit_vars: f.num_exit_vars,
            entry_func_node_len: f.entry_func_node_len,
            ret_addr_node: f.ret_addr_node,
            func_nodes: &f.func_nodes,
            preconditions: &f.preconditions,
            precond_steps: &f.precond_steps,
            postconditions: &f.postconditions,
            regions: &f.regions,
            region_invs: &f.region_invs,
            entry_core: f.entry_core,
            entry_overrides: &f.entry_overrides,
            exit_core: f.exit_core,
            exit_overrides: &f.exit_overrides,
            alt_exit: f.alt_exit.as_ref().map(OwnedAltExitSpec::as_cert_ref),
            blocks: blks,
            uses_simd: f.uses_simd,
            block_entry_ymms: &f.block_entry_ymms,
            exit_ymm: f.exit_ymm,
        })
        .collect();
    for (fi, fref) in func_refs.iter().enumerate() {
        if !check_func_wf_exec(fref, pe.rdata_base, &pe.rdata) {
            return format!(
                "check_func_wf_exec failed on func[{fi}] `{}`",
                merged[fi].name
            );
        }
    }
    for (fi, fref) in func_refs.iter().enumerate() {
        for bi in 0..fref.blocks.len() {
            let ok = if fref.uses_simd {
                uws_x86_ct::symbolic::simd_block::check_simd_leaf_block_cert(
                    &func_refs,
                    None,
                    fi,
                    bi,
                    &[],
                    &pe.code,
                    pe.code_base,
                    pe.rdata_base,
                    &pe.rdata,
                    SymbolicPolicy::M2,
                )
            } else {
                check_symbolic_block_cert(
                    &func_refs,
                    None,
                    fi,
                    bi,
                    &[],
                    &pe.code,
                    pe.code_base,
                    pe.rdata_base,
                    &pe.rdata,
                    SymbolicPolicy::M2,
                )
            };
            if !ok {
                return format!(
                    "check_block_cert_mode(M2) failed on func[{fi}] `{}` block[{bi}] @ {:#x}",
                    merged[fi].name, merged[fi].blocks[bi].entry_core.rip
                );
            }
        }
    }
    let bundle = CertBundle {
        funcs: &func_refs,
        irq_cert_idx: final_isr_idx,
        m3_funcs: None,
    };
    let layout_exec = layout.as_exec();
    if !check_symbolic_bundle(
        &bundle,
        Some(&layout_exec),
        &[],
        &pe.code,
        pe.code_base,
        &pe.rdata,
        pe.rdata_base,
        layout.sentinel_rip,
        SymbolicPolicy::M2,
    ) {
        return "check_bundle_mode(M2) failed (entry/sentinel/irq_cert_idx check)".to_string();
    }
    let root = &merged[0];
    if root.entry_rip != layout.run_network_rip
        || root.expected_irq_rip != Some(layout.isr_entry_rip)
        || root.num_func_vars != layout.num_func_vars
        || root.func_nodes != layout.func_nodes
        || root.preconditions != layout.preconditions
        || root.regions != layout.regions
        || root.region_invs != layout.region_invs
        || root.entry_overrides != layout.entry_overrides
        || root.entry_core != layout.entry_core
    {
        return "check_layout_matches_root_func mismatch".to_string();
    }
    for (bi, blk) in root.blocks.iter().enumerate() {
        if matches!(blk.term, OwnedTermCert::Ret(_) | OwnedTermCert::Iretq(_)) {
            return format!(
                "root `{}` block[{bi}] @ {:#x} terminates with Ret/Iretq (root must diverge)",
                root.name, blk.entry_core.rip
            );
        }
    }
    for (fi, f) in merged.iter().enumerate() {
        if let Err(e) = check_safety_func_stack_ok_mirror(f, layout.stack_top) {
            return format!("check_m2_func_stack_ok failed on func[{fi}]: {e}");
        }
        for (bi, blk) in f.blocks.iter().enumerate() {
            if let OwnedTermCert::Call(cc) = &blk.term {
                if (cc.callee_idx as usize) <= fi {
                    return format!(
                        "call-graph acyclicity violated: func[{fi}] `{}` block[{bi}] calls func[{}]",
                        f.name, cc.callee_idx
                    );
                }
                if merged
                    .get(cc.callee_idx as usize)
                    .is_some_and(|c| c.isr_frame_region.is_some())
                {
                    return format!(
                        "func[{fi}] `{}` block[{bi}] calls ISR func[{}]",
                        f.name, cc.callee_idx
                    );
                }
            }
            if let Err(e) = check_safety_block_exec_mirror(pe, f, bi) {
                return format!("func[{fi}] {e}");
            }
        }
    }
    format!(
        "passed check_bundle_mode(M2), layout match, acyclicity, check_m2_func_stack_ok, and check_safety_block_exec_mirror -> failed in frozen check_m2_bundle (funcs={})",
        merged.len()
    )
}

// ============================================================================
// Top-Level Standalone Module & Whole-Kernel Compositional Verification
// ============================================================================

/// Certify a single declared M2 module standalone against its declared `FnSpec`
/// (stopping as opaque contracts at any other declared boundary) and check its partial bundle.
#[allow(dead_code)]
pub fn verify_safety_module_on_pe(
    pe: &PeSections,
    symbols: &[(u64, String)],
    module_id: BoundaryModuleId,
) -> Result<ModuleCertResult, String> {
    verify_safety_module_on_pe_with_timeout(
        pe,
        symbols,
        module_id,
        DEFAULT_MODULE_DEADLINE_SECS,
        false,
    )
}

/// Certify a single declared M2 module standalone by case-insensitive `BoundaryModuleId::name()`.
pub fn verify_safety_single_module_by_name(
    pe: &PeSections,
    symbols: &[(u64, String)],
    module_name: &str,
    verbose: bool,
) -> Result<ModuleCertResult, String> {
    let globals = collect_steady_state_globals(symbols)?;
    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    let isr_cert = build_uws_irq_eoi_isr_cert(pe, symbols)?;
    let isr_entry_rip = isr_cert.entry_rip;
    let run_network_rip = find_module_rip(symbols, "run_network")
        .ok_or_else(|| "missing `run_network` symbol in build/uws-kernel.map".to_string())?;
    let (func_static_refs, _) =
        compute_transitive_static_refs(pe, symbols, run_network_rip, &globals)?;
    let table = super::registry::build_for_kernel(
        pe,
        symbols,
        &globals,
        &func_static_refs,
        isr_entry_rip,
        placement,
    )?;
    let needle = module_name.to_ascii_lowercase();
    let matched = table
        .contracts
        .iter()
        .find(|c| c.id.name().to_ascii_lowercase() == needle);
    let Some(contract) = matched else {
        let mut names: Vec<&'static str> = table.contracts.iter().map(|c| c.id.name()).collect();
        names.sort_unstable();
        names.dedup();
        return Err(format!(
            "unknown M2 module `{module_name}`; available: {}",
            names.join(", ")
        ));
    };
    verify_safety_module_with_table(
        pe,
        symbols,
        &table,
        &func_static_refs,
        &isr_cert,
        contract.id,
        DEFAULT_MODULE_DEADLINE_SECS,
        verbose,
    )
}

/// Certify a single declared M2 module standalone with configurable per-module timeout & verbosity.
#[allow(dead_code)]
pub fn verify_safety_module_on_pe_with_timeout(
    pe: &PeSections,
    symbols: &[(u64, String)],
    module_id: BoundaryModuleId,
    deadline_secs: u64,
    verbose: bool,
) -> Result<ModuleCertResult, String> {
    let globals = collect_steady_state_globals(symbols)?;
    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    let isr_cert = build_uws_irq_eoi_isr_cert(pe, symbols)?;
    let isr_entry_rip = isr_cert.entry_rip;
    let run_network_rip = find_module_rip(symbols, "run_network")
        .ok_or_else(|| "missing `run_network` symbol in build/uws-kernel.map".to_string())?;
    let (func_static_refs, _) =
        compute_transitive_static_refs(pe, symbols, run_network_rip, &globals)?;
    let table = super::registry::build_for_kernel(
        pe,
        symbols,
        &globals,
        &func_static_refs,
        isr_entry_rip,
        placement,
    )?;
    verify_safety_module_with_table(
        pe,
        symbols,
        &table,
        &func_static_refs,
        &isr_cert,
        module_id,
        deadline_secs,
        verbose,
    )
}

/// Certify a single concrete `(entry_rip, variant, nonvol_mask)` declared spec against `table`,
/// enforce its declared exit spec, inject M2 RSP/stack steps, and verify its partial bundle.
#[allow(clippy::too_many_arguments)]
fn reconstruct_and_check_cached_safety_unit(
    pe: &PeSections,
    table: &BoundaryContractTable,
    isr_cert: &OwnedFuncCert,
    unit: &CompositionalUnitCert,
    m2_stack_top: Option<u64>,
) -> Result<(), String> {
    reconstruct_and_check_cached_unit(pe, table, isr_cert, unit, m2_stack_top, None)
}

fn verify_cached_root_matches_layout(
    pe: &PeSections,
    layout: &OwnedSteadyStateLayout,
    root_cert: &OwnedFuncCert,
    is_m3: bool,
) -> Result<(), String> {
    if root_cert.entry_rip != layout.run_network_rip {
        return Err(format!(
            "cached root entry_rip mismatch: {:#x} != {:#x}",
            root_cert.entry_rip, layout.run_network_rip
        ));
    }
    if root_cert.expected_irq_rip != Some(layout.isr_entry_rip) {
        return Err("cached root expected_irq_rip mismatch".to_string());
    }
    if root_cert.num_func_vars != layout.num_func_vars {
        return Err("cached root num_func_vars mismatch".to_string());
    }
    if !root_cert.func_nodes.starts_with(&layout.func_nodes) {
        return Err("cached root func_nodes prefix mismatch".to_string());
    }
    if root_cert.preconditions != layout.preconditions {
        return Err("cached root preconditions mismatch".to_string());
    }
    if root_cert.regions != layout.regions {
        return Err("cached root regions mismatch".to_string());
    }
    if root_cert.entry_overrides != layout.entry_overrides {
        return Err("cached root entry_overrides mismatch".to_string());
    }
    if root_cert.entry_core != layout.entry_core {
        return Err("cached root entry_core mismatch".to_string());
    }
    for (bi, blk) in root_cert.blocks.iter().enumerate() {
        if matches!(blk.term, OwnedTermCert::Ret(_) | OwnedTermCert::Iretq(_)) {
            return Err(format!(
                "cached root block[{bi}] @ {:#x} terminates with Ret/Iretq",
                blk.entry_core.rip
            ));
        }
    }
    let mut candidate = layout.clone();
    candidate.func_nodes = root_cert.func_nodes.clone();
    candidate.region_invs = root_cert.region_invs.clone();
    crate::witness::verify_post_synthesis_layout_witness(
        &candidate,
        pe.rdata_base,
        &pe.rdata,
        is_m3,
    )
    .map(|_| ())
}

fn reconstruct_and_check_cached_secrecy_unit(
    pe: &PeSections,
    table: &BoundaryContractTable,
    isr_cert: &OwnedFuncCert,
    isr_m3_cert: &OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    unit: &CompositionalUnitCert,
) -> Result<(), String> {
    reconstruct_and_check_cached_unit(pe, table, isr_cert, unit, None, Some((isr_m3_cert, rps)))
}

fn reconstruct_and_check_cached_unit(
    pe: &PeSections,
    table: &BoundaryContractTable,
    isr_cert: &OwnedFuncCert,
    unit: &CompositionalUnitCert,
    m2_stack_top: Option<u64>,
    m3: Option<(&OwnedFuncReleaseCert, &[ReleasePointSpec])>,
) -> Result<(), String> {
    if let Some(ref sp) = unit.declared_spec {
        sp.matches_func_cert_spec(&unit.root_cert)
            .map_err(|e| format!("cached unit spec mismatch for `{}`: {e}", unit.name))?;
        if m3.is_some() {
            let m3_root = unit
                .m3_root_cert
                .as_ref()
                .ok_or_else(|| "cached M3 unit: missing m3_root_cert".to_string())?;
            sp.matches_release_func_cert_spec(m3_root)
                .map_err(|e| format!("cached M3 unit spec mismatch for `{}`: {e}", unit.name))?;
        }
    }
    let total_funcs = 1
        + unit.internal_callees.len()
        + unit.stub_targets.len()
        + usize::from(unit.local_isr_idx.is_some());
    let mut partial_funcs: Vec<Option<OwnedFuncCert>> = vec![None; total_funcs];
    let mut partial_m3_funcs: Vec<Option<OwnedFuncReleaseCert>> = m3
        .is_some()
        .then(|| vec![None; total_funcs])
        .unwrap_or_default();
    let mut stub_spec_pairs: Vec<Option<(OwnedFuncCert, OwnedFuncReleaseCert)>> = m3
        .is_some()
        .then(|| vec![None; total_funcs])
        .unwrap_or_default();
    partial_funcs[0] = Some(unit.root_cert.clone());
    if m3.is_some() {
        partial_m3_funcs[0] = Some(
            unit.m3_root_cert
                .clone()
                .ok_or_else(|| "cached M3 unit: missing m3_root_cert".to_string())?,
        );
    }
    if let Some(isr_idx) = unit.local_isr_idx {
        let slot = partial_funcs
            .get_mut(isr_idx as usize)
            .ok_or_else(|| format!("cached unit: local_isr_idx {isr_idx} out of bounds"))?;
        *slot = Some(isr_cert.clone());
        if let Some((isr_m3_cert, _)) = m3 {
            let mslot = partial_m3_funcs
                .get_mut(isr_idx as usize)
                .ok_or_else(|| format!("cached M3 unit: local_isr_idx {isr_idx} out of bounds"))?;
            *mslot = Some(isr_m3_cert.clone());
        }
    }
    for (&idx, f) in &unit.internal_callees {
        let slot = partial_funcs
            .get_mut(idx as usize)
            .ok_or_else(|| format!("cached unit: internal_callee idx {idx} out of bounds"))?;
        *slot = Some(f.clone());
        if m3.is_some() {
            let mf = unit.m3_internal_callees.get(&idx).ok_or_else(|| {
                format!("cached M3 unit: missing m3_internal_callee for idx {idx}")
            })?;
            let mslot = partial_m3_funcs
                .get_mut(idx as usize)
                .ok_or_else(|| format!("cached M3 unit: internal idx {idx} out of bounds"))?;
            *mslot = Some(mf.clone());
        }
    }
    let mut stub_indices = HashSet::new();
    let mut stub_specs = HashMap::new();
    for (&idx, &(rip, variant, nv_mask)) in &unit.stub_targets {
        let contract = table
            .lookup_by_rip(rip)
            .ok_or_else(|| format!("cached unit: unknown boundary stub {rip:#x}"))?;
        let spec = contract
            .spec_variant(variant)
            .ok_or_else(|| format!("cached unit: unknown stub variant {variant}"))?
            .project_nonvol_mask(nv_mask);
        let wf_fn = spec.to_wf_stub_cert_for_partial_check();
        let slot = partial_funcs
            .get_mut(idx as usize)
            .ok_or_else(|| format!("cached unit: stub idx {idx} out of bounds"))?;
        *slot = Some(wf_fn.clone());
        if m3.is_some() {
            let wf_m3 = spec.to_wf_stub_release_cert_for_partial_check();
            let mslot = partial_m3_funcs
                .get_mut(idx as usize)
                .ok_or_else(|| format!("cached M3 unit: stub idx {idx} out of bounds"))?;
            *mslot = Some(wf_m3.clone());
            stub_spec_pairs[idx as usize] = Some((wf_fn, wf_m3));
        }
        stub_indices.insert(idx);
        stub_specs.insert(idx, spec);
    }
    let partial_funcs: Vec<OwnedFuncCert> = partial_funcs
        .into_iter()
        .map(|o| o.ok_or_else(|| "cached unit: missing function slot".to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    if let Some((_, rps)) = m3 {
        let partial_m3_funcs: Vec<OwnedFuncReleaseCert> = partial_m3_funcs
            .into_iter()
            .map(|o| o.ok_or_else(|| "cached M3 unit: missing m3 function slot".to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        let stub_specs_refs: Vec<Option<(&OwnedFuncCert, &OwnedFuncReleaseCert)>> = stub_spec_pairs
            .iter()
            .map(|o| o.as_ref().map(|(f, m)| (f, m)))
            .collect();
        check_partial_secrecy_bundle(
            pe.code_base,
            &pe.code,
            pe.rdata_base,
            &pe.rdata,
            rps,
            &partial_funcs,
            &partial_m3_funcs,
            &stub_indices,
            &stub_specs_refs,
        )
    } else {
        check_partial_module_bundle(pe, &partial_funcs, &stub_indices, &stub_specs, m2_stack_top)
    }
}

fn certify_declared_spec_unit(
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    spec: &DeclaredFnSpec,
    unit_key: (u64, usize, u16),
    deadline_secs: u64,
    verbose: bool,
) -> Result<(CompositionalUnitCert, usize, usize, u32), String> {
    let (u, b, i, o, _) = certify_declared_spec_unit_inner_with_hit(
        pe,
        symbols,
        table,
        func_static_refs,
        isr_cert,
        None,
        spec,
        unit_key,
        deadline_secs,
        verbose,
    )?;
    Ok((u, b, i, o))
}

#[allow(clippy::too_many_arguments)]
fn certify_declared_spec_unit_with_hit(
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    spec: &DeclaredFnSpec,
    unit_key: (u64, usize, u16),
    deadline_secs: u64,
    verbose: bool,
) -> Result<(CompositionalUnitCert, usize, usize, u32, bool), String> {
    certify_declared_spec_unit_inner_with_hit(
        pe,
        symbols,
        table,
        func_static_refs,
        isr_cert,
        None,
        spec,
        unit_key,
        deadline_secs,
        verbose,
    )
}

#[allow(clippy::too_many_arguments)]
fn certify_declared_secrecy_spec_unit(
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    isr_m3_cert: &OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    spec: &DeclaredFnSpec,
    unit_key: (u64, usize, u16),
    deadline_secs: u64,
    verbose: bool,
) -> Result<(CompositionalUnitCert, usize, usize, u32), String> {
    let (u, b, i, o, _) = certify_declared_spec_unit_inner_with_hit(
        pe,
        symbols,
        table,
        func_static_refs,
        isr_cert,
        Some((isr_m3_cert, rps)),
        spec,
        unit_key,
        deadline_secs,
        verbose,
    )?;
    Ok((u, b, i, o))
}

#[allow(clippy::too_many_arguments)]
fn certify_declared_secrecy_spec_unit_with_hit(
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    isr_m3_cert: &OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    spec: &DeclaredFnSpec,
    unit_key: (u64, usize, u16),
    deadline_secs: u64,
    verbose: bool,
) -> Result<(CompositionalUnitCert, usize, usize, u32, bool), String> {
    certify_declared_spec_unit_inner_with_hit(
        pe,
        symbols,
        table,
        func_static_refs,
        isr_cert,
        Some((isr_m3_cert, rps)),
        spec,
        unit_key,
        deadline_secs,
        verbose,
    )
}

#[allow(clippy::too_many_arguments)]
fn certify_declared_spec_unit_inner_with_hit(
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    m3: Option<(&OwnedFuncReleaseCert, &[ReleasePointSpec])>,
    spec: &DeclaredFnSpec,
    unit_key: (u64, usize, u16),
    deadline_secs: u64,
    verbose: bool,
) -> Result<(CompositionalUnitCert, usize, usize, u32, bool), String> {
    let use_cache = cache_enabled(false);
    let cache_entry = if use_cache {
        let tag = match m3 {
            Some(_) => b"M3_UNIT".as_slice(),
            None => b"M2_UNIT".as_slice(),
        };
        let rps_opt = m3.map(|(_, rps)| rps);
        Some(build_spec_cache_key_and_manifest(
            tag,
            pe,
            symbols,
            table,
            isr_cert.entry_rip,
            spec,
            rps_opt,
        ))
    } else {
        None
    };
    if let Some((ref key, ref manifest)) = cache_entry {
        let dir = cache_dir();
        if let Some((unit, was_rebased)) =
            load_and_rebase_cached_unit(&dir, key, manifest, unit_key, Some(spec))
        {
            let cache_res = match m3 {
                Some((isr_m3_cert, rps)) => reconstruct_and_check_cached_secrecy_unit(
                    pe,
                    table,
                    isr_cert,
                    isr_m3_cert,
                    rps,
                    &unit,
                ),
                None => reconstruct_and_check_cached_safety_unit(
                    pe,
                    table,
                    isr_cert,
                    &unit,
                    Some(table.stack_top),
                ),
            };
            if let Err(ref e) = cache_res {
                if verbose || std::env::var_os("UWS_CERT_CACHE_DEBUG").is_some() {
                    eprintln!(
                        "[cert-cache] recheck rejected `{}` (rebased={was_rebased}): {e}",
                        unit.name
                    );
                }
            }
            if cache_res.is_ok() {
                record_cache_hit(was_rebased);
                let total_blocks = unit.root_cert.blocks.len()
                    + unit
                        .internal_callees
                        .values()
                        .map(|f| f.blocks.len())
                        .sum::<usize>();
                let internal_funcs = unit.internal_callees.len();
                let obs = compute_observed_stack_bytes(
                    &unit.root_cert,
                    &unit.boundary_calls,
                    spec.max_stack_bytes,
                );
                return Ok((unit, total_blocks, internal_funcs, obs, true));
            }
        }
        record_cache_miss();
    }
    let mut builder = BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
    builder.set_deadline_secs(deadline_secs);
    builder.max_total_steps = 5_000_000;
    let isr_postorder_idx = builder.postorder_callees.len();
    builder.postorder_callees.push(OwnedCertifiedFunc::new(
        isr_cert.clone(),
        m3.map(|(mc, _)| mc.clone()),
    ));
    builder.m2 = Some(SafetyExplorerConfig {
        stack_top: table.stack_top,
        nic_base: table.placement.nic_base,
        isr_entry_rip: isr_cert.entry_rip,
        isr_postorder_idx,
        isr_scratch_bytes: 8,
        // `step_m3_inst_exec` requires `hint.st_promote.is_none()` and rejects ST RNG.
        single_trace_pub_rng: m3.is_none(),
        verbose,
        func_static_refs: func_static_refs.clone(),
    });
    if let Some((_, rps)) = m3 {
        builder.m3 = Some(SecrecyExplorerConfig::new(rps.to_vec()));
    }
    builder.m2_contracts = Some(table.clone());
    builder.active_contract_root_rip = Some(spec.entry_rip);

    let efn = spec.entry_func_node_len as usize;
    let func_dag = SymDag::from_nodes(spec.num_func_vars, spec.func_nodes[..efn].to_vec());
    let (mut cert, mut m3_cert_opt) = if m3.is_some() {
        let (c, mc) = builder.certify_secrecy_function_with_entry_prs(
            spec.name.clone(),
            spec.entry_rip,
            func_dag,
            spec.ret_addr_node,
            spec.preconditions.clone(),
            spec.regions.clone(),
            spec.region_invs.clone(),
            spec.entry_core,
            spec.entry_overrides.clone(),
            spec.entry_pub_ranges.clone(),
        )?;
        (c, Some(mc))
    } else {
        let c = builder.certify_function_with_invs(
            spec.name.clone(),
            spec.entry_rip,
            func_dag,
            spec.ret_addr_node,
            spec.preconditions.clone(),
            spec.regions.clone(),
            spec.region_invs.clone(),
            spec.entry_core,
            spec.entry_overrides.clone(),
        )?;
        (c, None)
    };

    let rps_slice = m3.map(|(_, rps)| rps).unwrap_or(&[]);
    enforce_declared_exit_spec_with_release(&mut cert, m3_cert_opt.as_mut(), spec, pe, rps_slice)?;
    if let Some(ref mut mc) = m3_cert_opt {
        uws_ct_explorer::explorer::compute_secrecy_untouched_masks(
            &cert,
            mc,
            &builder.postorder_callees,
            Some(spec.alt_exit_untouched_regions),
            pe.code_base,
            &pe.code,
        )?;
    }
    let root_obs =
        compute_observed_stack_bytes(&cert, &builder.boundary_calls, spec.max_stack_bytes);
    let m3_arg = m3_cert_opt.zip(m3.map(|(_, rps)| rps));
    let (unit, total_blocks, internal_funcs, unit_obs) =
        finalize_compositional_unit_inner(pe, builder, cert, m3_arg, unit_key, Some(spec.clone()))?;
    if let Some((ref key, ref manifest)) = cache_entry {
        let dir = cache_dir();
        let _ = write_cached_unit(&dir, key, &unit, manifest);
    }
    Ok((
        unit,
        total_blocks,
        internal_funcs,
        unit_obs.max(root_obs),
        false,
    ))
}

/// Core reusable standalone module certifier against a pre-built `BoundaryContractTable`.
#[allow(clippy::too_many_arguments)]
pub fn verify_safety_module_with_table(
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    module_id: BoundaryModuleId,
    deadline_secs: u64,
    verbose: bool,
) -> Result<ModuleCertResult, String> {
    let t0 = Instant::now();
    let contract = table.lookup_by_id(module_id).ok_or_else(|| {
        format!(
            "module `{}` (`{}`) not present as a standalone symbol in binary (may be inlined)",
            module_id.name(),
            module_id.fn_suffix()
        )
    })?;
    let symbol_name = symbols
        .iter()
        .find(|(a, _)| *a == contract.entry_rip)
        .map(|(_, s)| s.clone())
        .unwrap_or_else(|| contract.fn_suffix.to_string());

    if module_id == BoundaryModuleId::IsrEoi {
        super::super::steady_state::verify_isr_standalone(pe, symbols)?;
        let elapsed_ms = t0.elapsed().as_millis();
        let unit = CompositionalUnitCert {
            key: (isr_cert.entry_rip, 0, 0),
            name: isr_cert.name.clone(),
            root_cert: isr_cert.clone(),
            internal_callees: HashMap::new(),
            stub_targets: HashMap::new(),
            local_isr_idx: None,
            boundary_calls: Vec::new(),
            declared_spec: Some(contract.spec.clone()),
            m3_root_cert: None,
            m3_internal_callees: HashMap::new(),
        };
        return Ok(ModuleCertResult {
            module_id,
            symbol_name,
            entry_rip: isr_cert.entry_rip,
            elapsed_ms,
            blocks: isr_cert.blocks.len(),
            internal_funcs: 0,
            declared_stack_bytes: 8,
            observed_stack_bytes: 8,
            boundary_calls: Vec::new(),
            unit,
            alt_units: Vec::new(),
        });
    }

    let certify_variant = |variant: usize, spec: &DeclaredFnSpec| {
        certify_declared_spec_unit(
            pe,
            symbols,
            table,
            func_static_refs,
            isr_cert,
            spec,
            (spec.entry_rip, variant, spec.preserved_nonvol_mask()),
            deadline_secs,
            verbose,
        )
    };

    let (unit, mut total_blocks, mut internal_funcs, mut observed_stack_bytes) =
        certify_variant(0, &contract.spec)?;
    let mut all_boundary_calls = unit.boundary_calls.clone();
    let mut alt_units = Vec::new();
    for (ai, alt_spec) in contract.alt_specs.iter().enumerate() {
        let (au, ab, ai_f, aobs) = certify_variant(ai + 1, alt_spec)?;
        total_blocks += ab;
        internal_funcs += ai_f;
        observed_stack_bytes = observed_stack_bytes.max(aobs);
        all_boundary_calls.extend(au.boundary_calls.iter().cloned());
        alt_units.push(au);
    }

    Ok(ModuleCertResult {
        module_id,
        symbol_name,
        entry_rip: contract.entry_rip,
        elapsed_ms: t0.elapsed().as_millis(),
        blocks: total_blocks,
        internal_funcs,
        declared_stack_bytes: contract.max_stack_bytes,
        observed_stack_bytes,
        boundary_calls: all_boundary_calls,
        unit,
        alt_units,
    })
}

/// Certify `run_network` root (`L3`) standalone against a pre-built `BoundaryContractTable`,
/// stopping as opaque contracts at every declared L0/L1/L2 boundary.
#[allow(clippy::too_many_arguments, dead_code)]
pub fn verify_safety_run_network_root_with_table(
    pe: &PeSections,
    symbols: &[(u64, String)],
    globals: &[StaticGlobalRegion],
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    sentinel_rip: u64,
    deadline_secs: u64,
    verbose: bool,
) -> Result<(u64, u128, usize, usize, u32, u32, Vec<BoundaryCallEdge>), String> {
    let t0 = Instant::now();
    let isr_entry_rip = isr_cert.entry_rip;
    let (mut layout, ret_addr_node) =
        build_steady_state_layout(pe, symbols, sentinel_rip, globals, table.placement)?;
    let declared_stack = ((layout.stack_top - 8)
        - match layout.func_nodes[layout.regions[0].base_node as usize] {
            SymNode::Const(b) => b,
            _ => 0,
        }) as u32;
    let mut builder = BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
    builder.set_deadline_secs(deadline_secs);
    builder.max_total_steps = 10_000_000;
    let isr_postorder_idx = builder.postorder_callees.len();
    builder
        .postorder_callees
        .push(OwnedCertifiedFunc::base_only(isr_cert.clone()));
    builder.m2 = Some(SafetyExplorerConfig {
        stack_top: layout.stack_top,
        nic_base: table.placement.nic_base,
        isr_entry_rip,
        isr_postorder_idx,
        isr_scratch_bytes: 8,
        single_trace_pub_rng: true,
        verbose,
        func_static_refs: func_static_refs.clone(),
    });
    builder.m2_contracts = Some(table.clone());
    builder.active_contract_root_rip = Some(layout.run_network_rip);

    let root_dag = SymDag::from_nodes(layout.num_func_vars, layout.func_nodes.clone());
    let root_cert = builder.certify_function_with_invs(
        "run_network".to_string(),
        layout.run_network_rip,
        root_dag,
        ret_addr_node,
        layout.preconditions.clone(),
        layout.regions.clone(),
        layout.region_invs.clone(),
        layout.entry_core,
        layout.entry_overrides.clone(),
    )?;
    layout.func_nodes = root_cert.func_nodes.clone();
    layout.region_invs = root_cert.region_invs.clone();
    let root_obs =
        compute_observed_stack_bytes(&root_cert, &builder.boundary_calls, declared_stack);
    let (root_unit, total_blocks, internal_funcs, unit_obs) =
        finalize_compositional_unit_with_stack(
            pe,
            builder,
            root_cert,
            (layout.run_network_rip, 0, 0),
            None,
        )?;
    let observed_stack = unit_obs.max(root_obs);
    Ok((
        layout.run_network_rip,
        t0.elapsed().as_millis(),
        total_blocks,
        internal_funcs,
        observed_stack,
        declared_stack,
        root_unit.boundary_calls,
    ))
}

/// Compositional whole-kernel M2 verification:
/// 1. Verifies `uws_irq_eoi_isr` standalone and builds the declared `BoundaryContractTable`,
/// 2. Certifies `run_network` root first against the `BoundaryContractTable` (discharging every module
///    call against its declared contract),
/// 3. Runs a demand-driven deterministic BFS over every reachable unique `(rip, variant, nv_mask)`
///    boundary stub so each reachable module contract is certified ONCE with zero duplicate work,
/// 4. Merges all unique certified `OwnedFuncCert`s (root, reachable modules, internal helpers, and
///    `uws_irq_eoi_isr`) into ONE unified `CertBundle`, verifies global acyclicity + 512 KiB stack
///    bounds, and checks the complete bundle through frozen `uws_x86_ct::symbolic::safety_cfi::check_m2_bundle`!
#[allow(dead_code)]
pub fn verify_safety_compositional_on_pe(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<SafetyCertSummary, String> {
    verify_safety_compositional_on_pe_opts(
        pe,
        symbols,
        DEFAULT_STEADY_STATE_SENTINEL_RIP,
        DEFAULT_MODULE_DEADLINE_SECS,
        false,
    )
}

#[allow(dead_code)]
pub fn verify_safety_compositional_on_pe_opts(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
) -> Result<SafetyCertSummary, String> {
    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    let (summary, _layout, _funcs, _irq_idx) = verify_safety_compositional_on_pe_at_with_bundle(
        pe,
        symbols,
        sentinel_rip,
        per_module_deadline_secs,
        verbose,
        placement,
    )?;
    Ok(summary)
}

#[allow(dead_code)]
pub fn verify_safety_compositional_on_pe_opts_with_bundle(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
) -> Result<
    (
        SafetyCertSummary,
        OwnedSteadyStateLayout,
        Vec<OwnedFuncCert>,
        Option<u16>,
    ),
    String,
> {
    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    verify_safety_compositional_on_pe_at_with_bundle(
        pe,
        symbols,
        sentinel_rip,
        per_module_deadline_secs,
        verbose,
        placement,
    )
}

#[allow(dead_code)]
pub fn verify_safety_compositional_on_pe_at(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
    placement: SteadyStatePlacement,
) -> Result<SafetyCertSummary, String> {
    let (summary, _layout, _funcs, _irq_idx) = verify_safety_compositional_on_pe_at_with_bundle(
        pe,
        symbols,
        sentinel_rip,
        per_module_deadline_secs,
        verbose,
        placement,
    )?;
    Ok(summary)
}

#[derive(Clone, Copy)]
enum SafetyRootMode {
    RunNetwork,
    ServeLoop,
    FrontendServeLoop,
    PodVaultWorkerLoop,
}

#[allow(dead_code)]
pub fn verify_serve_loop_safety_compositional_on_pe_with_bundle(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
) -> Result<
    (
        SafetyCertSummary,
        OwnedSteadyStateLayout,
        Vec<OwnedFuncCert>,
        Option<u16>,
    ),
    String,
> {
    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    verify_safety_compositional_inner(
        pe,
        symbols,
        sentinel_rip,
        per_module_deadline_secs,
        verbose,
        placement,
        SafetyRootMode::ServeLoop,
    )
}

#[allow(dead_code)]
pub fn verify_frontend_serve_loop_safety_compositional_on_pe_with_bundle(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
) -> Result<
    (
        SafetyCertSummary,
        OwnedSteadyStateLayout,
        Vec<OwnedFuncCert>,
        Option<u16>,
    ),
    String,
> {
    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    verify_safety_compositional_inner(
        pe,
        symbols,
        sentinel_rip,
        per_module_deadline_secs,
        verbose,
        placement,
        SafetyRootMode::FrontendServeLoop,
    )
}

#[allow(dead_code)]
pub fn verify_pod_vault_safety_compositional_on_pe_with_bundle(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
) -> Result<
    (
        SafetyCertSummary,
        OwnedSteadyStateLayout,
        Vec<OwnedFuncCert>,
        Option<u16>,
    ),
    String,
> {
    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    verify_safety_compositional_inner(
        pe,
        symbols,
        sentinel_rip,
        per_module_deadline_secs,
        verbose,
        placement,
        SafetyRootMode::PodVaultWorkerLoop,
    )
}

#[allow(dead_code)]
pub fn verify_safety_compositional_on_pe_at_with_bundle(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
    placement: SteadyStatePlacement,
) -> Result<
    (
        SafetyCertSummary,
        OwnedSteadyStateLayout,
        Vec<OwnedFuncCert>,
        Option<u16>,
    ),
    String,
> {
    verify_safety_compositional_inner(
        pe,
        symbols,
        sentinel_rip,
        per_module_deadline_secs,
        verbose,
        placement,
        SafetyRootMode::RunNetwork,
    )
}

fn verify_safety_compositional_inner(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
    placement: SteadyStatePlacement,
    root_mode: SafetyRootMode,
) -> Result<
    (
        SafetyCertSummary,
        OwnedSteadyStateLayout,
        Vec<OwnedFuncCert>,
        Option<u16>,
    ),
    String,
> {
    let globals = match root_mode {
        SafetyRootMode::RunNetwork | SafetyRootMode::ServeLoop => {
            collect_steady_state_globals(symbols)?
        }
        SafetyRootMode::FrontendServeLoop => collect_frontend_globals(symbols)?,
        SafetyRootMode::PodVaultWorkerLoop => collect_pod_vault_globals(symbols)?,
    };
    super::super::steady_state::verify_isr_standalone(pe, symbols)?;
    let isr_cert = build_uws_irq_eoi_isr_cert(pe, symbols)?;
    let isr_entry_rip = isr_cert.entry_rip;
    let (mut layout, ret_addr_node) = match root_mode {
        SafetyRootMode::RunNetwork => {
            build_steady_state_layout(pe, symbols, sentinel_rip, &globals, placement)?
        }
        SafetyRootMode::ServeLoop => {
            build_serve_loop_safety_layout(pe, symbols, sentinel_rip, &globals, placement)?
        }
        SafetyRootMode::FrontendServeLoop => {
            build_frontend_serve_loop_safety_layout(pe, symbols, sentinel_rip, &globals, placement)?
        }
        SafetyRootMode::PodVaultWorkerLoop => {
            build_pod_vault_safety_layout(pe, symbols, sentinel_rip, &globals, placement)?
        }
    };
    let (root_name, root_cache_tag, nic_base_cfg) = match root_mode {
        SafetyRootMode::RunNetwork => ("run_network", &b"M2_ROOT"[..], placement.nic_base),
        SafetyRootMode::ServeLoop => ("serve_loop", &b"M2_SL_ROOT"[..], placement.nic_base),
        SafetyRootMode::FrontendServeLoop => (
            "frontend_serve_loop",
            &b"M2_PV_FE_ROOT"[..],
            placement.nic_base,
        ),
        SafetyRootMode::PodVaultWorkerLoop => {
            ("pod_vault_worker_loop", &b"M2_PV_VAULT_ROOT"[..], 0u64)
        }
    };
    let (func_static_refs, indirect_branches) = match root_mode {
        SafetyRootMode::RunNetwork | SafetyRootMode::ServeLoop => {
            // Always compute `func_static_refs` from `run_network` so the boundary contract table
            // and `cert-cache` keys are 100% identical between `run_network` and `serve_loop` M2.
            let run_network_rip = find_module_rip(symbols, "run_network").ok_or_else(|| {
                "missing `run_network` symbol in build/uws-kernel.map".to_string()
            })?;
            let (refs, rn_ind) =
                compute_transitive_static_refs(pe, symbols, run_network_rip, &globals)?;
            let ind = if matches!(root_mode, SafetyRootMode::ServeLoop) {
                compute_transitive_static_refs(pe, symbols, layout.run_network_rip, &globals)?.1
            } else {
                rn_ind
            };
            (refs, ind)
        }
        SafetyRootMode::FrontendServeLoop | SafetyRootMode::PodVaultWorkerLoop => {
            compute_transitive_static_refs(pe, symbols, layout.run_network_rip, &globals)?
        }
    };
    if indirect_branches > 0 {
        return Err(format!(
            "M2 CFI gate failed: {indirect_branches} indirect branches in `{root_name}` steady-state graph"
        ));
    }

    let table = match root_mode {
        SafetyRootMode::RunNetwork | SafetyRootMode::ServeLoop => {
            super::registry::build_for_kernel(
                pe,
                symbols,
                &globals,
                &func_static_refs,
                isr_entry_rip,
                placement,
            )?
        }
        SafetyRootMode::FrontendServeLoop | SafetyRootMode::PodVaultWorkerLoop => {
            super::registry::build_for_kernel_with_root(
                pe,
                symbols,
                &globals,
                &func_static_refs,
                isr_entry_rip,
                placement,
                false,
                root_name,
                true,
            )?
        }
    };

    let inner_verbose = verbose && std::env::var_os("M2_VERBOSE").is_some();
    let show_top = profile_enabled(verbose);
    let priorities = compute_module_priorities(pe, &table);
    let max_workers = std::env::var("UWS_M2_WORKERS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4)
        });

    let layout_template = &layout;
    let run_root = || -> Result<RootRunOutcome, String> {
        let t_root = Instant::now();
        let mut root_layout = layout_template.clone();
        let use_cache = cache_enabled(false);
        let root_cache_entry = if use_cache {
            Some(build_layout_cache_key_and_manifest(
                root_cache_tag,
                pe,
                symbols,
                &table,
                isr_entry_rip,
                &root_layout,
                None,
            ))
        } else {
            None
        };
        if let Some((ref key, ref manifest)) = root_cache_entry {
            let dir = cache_dir();
            if let Some((unit, was_rebased)) = load_and_rebase_cached_unit(
                &dir,
                key,
                manifest,
                (root_layout.run_network_rip, 0, 0),
                None,
            ) {
                if reconstruct_and_check_cached_safety_unit(
                    pe,
                    &table,
                    &isr_cert,
                    &unit,
                    Some(root_layout.stack_top),
                )
                .is_ok()
                    && verify_cached_root_matches_layout(pe, &root_layout, &unit.root_cert, false)
                        .is_ok()
                {
                    record_cache_hit(was_rebased);
                    let total_blocks = unit.root_cert.blocks.len()
                        + unit
                            .internal_callees
                            .values()
                            .map(|f| f.blocks.len())
                            .sum::<usize>();
                    let internal_funcs = unit.internal_callees.len();
                    root_layout.func_nodes = unit.root_cert.func_nodes.clone();
                    root_layout.region_invs = unit.root_cert.region_invs.clone();
                    let elapsed_ms = t_root.elapsed().as_millis();
                    if verbose {
                        eprintln!(
                            "[m2-comp] root `run_network` CACHE HIT in {elapsed_ms} ms (rebased={was_rebased}, blocks={total_blocks}, internals={internal_funcs}, boundaries={})",
                            unit.stub_targets.len(),
                        );
                    }
                    return Ok(RootRunOutcome {
                        unit,
                        layout: root_layout,
                        elapsed_ms,
                        cache_hit: true,
                    });
                }
            }
            record_cache_miss();
        }
        let mut builder =
            BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
        builder.set_deadline_secs(per_module_deadline_secs * 2);
        builder.max_total_steps = 10_000_000;
        let isr_postorder_idx = builder.postorder_callees.len();
        builder
            .postorder_callees
            .push(OwnedCertifiedFunc::base_only(isr_cert.clone()));
        builder.m2 = Some(SafetyExplorerConfig {
            stack_top: root_layout.stack_top,
            nic_base: nic_base_cfg,
            isr_entry_rip,
            isr_postorder_idx,
            isr_scratch_bytes: 8,
            single_trace_pub_rng: true,
            verbose: inner_verbose,
            func_static_refs: func_static_refs.clone(),
        });
        builder.m2_contracts = Some(table.clone());
        builder.active_contract_root_rip = Some(root_layout.run_network_rip);

        let root_dag =
            SymDag::from_nodes(root_layout.num_func_vars, root_layout.func_nodes.clone());
        let root_cert = builder.certify_function_with_invs(
            root_name.to_string(),
            root_layout.run_network_rip,
            root_dag,
            ret_addr_node,
            root_layout.preconditions.clone(),
            root_layout.regions.clone(),
            root_layout.region_invs.clone(),
            root_layout.entry_core,
            root_layout.entry_overrides.clone(),
        )?;
        root_layout.func_nodes = root_cert.func_nodes.clone();
        root_layout.region_invs = root_cert.region_invs.clone();

        let (unit, blocks, internals) = finalize_compositional_unit(
            pe,
            builder,
            root_cert,
            (root_layout.run_network_rip, 0, 0),
            None,
        )?;
        if let Some((ref key, ref manifest)) = root_cache_entry {
            let dir = cache_dir();
            let _ = write_cached_unit(&dir, key, &unit, manifest);
        }
        let elapsed_ms = t_root.elapsed().as_millis();
        if verbose {
            eprintln!(
                "[m2-comp] root `run_network` OK in {elapsed_ms} ms (blocks={blocks}, internals={internals}, boundaries={})",
                unit.stub_targets.len(),
            );
        }
        Ok(RootRunOutcome {
            unit,
            layout: root_layout,
            elapsed_ms,
            cache_hit: false,
        })
    };

    let run_full = |target_rip: u64,
                    variant: usize,
                    full_nv: u16|
     -> Result<FullRunOutcome, String> {
        let contract = table
            .lookup_by_rip(target_rip)
            .ok_or_else(|| format!("compositional merge: unknown boundary RIP {target_rip:#x}"))?;
        let base_spec = contract.spec_variant(variant).ok_or_else(|| {
            format!(
                "compositional merge: unknown variant {variant} for `{}` @ {target_rip:#x}",
                contract.id.name()
            )
        })?;
        let t_mod = Instant::now();
        let (unit, mod_blocks, mod_internals, _, cache_hit) = certify_declared_spec_unit_with_hit(
            pe,
            symbols,
            &table,
            &func_static_refs,
            &isr_cert,
            base_spec,
            (target_rip, variant, full_nv),
            per_module_deadline_secs,
            inner_verbose,
        )
        .map_err(|e| {
            format!(
                "compositional module `{}` (rip={target_rip:#x}, variant={variant}, nv={full_nv:#x}) failed: {e}",
                contract.id.name()
            )
        })?;
        let elapsed_ms = t_mod.elapsed().as_millis();
        if verbose {
            eprintln!(
                "[m2-comp] `{}` (variant={variant}, nv={full_nv:#x}) {} in {elapsed_ms} ms (blocks={mod_blocks}, internals={mod_internals}, boundaries={})",
                contract.id.name(),
                if cache_hit { "CACHE HIT" } else { "OK" },
                unit.stub_targets.len(),
            );
        }
        Ok(FullRunOutcome {
            unit,
            elapsed_ms,
            cache_hit,
            label: format!("{}[v={variant},nv={full_nv:#x}]", contract.id.name()),
        })
    };

    let run_subset = |target_rip: u64,
                      variant: usize,
                      nv_mask: u16,
                      full_unit: &Arc<CompositionalUnitCert>|
     -> Result<SubsetRunOutcome, String> {
        let contract = table.lookup_by_rip(target_rip).unwrap();
        let base_spec = contract.spec_variant(variant).unwrap();
        let t_proj = Instant::now();
        match uws_ct_explorer::contracts::project_nv::try_project_unit_nonvol_mask(
            pe,
            &table,
            &isr_cert,
            full_unit,
            base_spec,
            nv_mask,
            Some(layout_template.stack_top),
        ) {
            Ok(unit) => {
                let proj_ms = t_proj.elapsed().as_millis();
                if verbose {
                    eprintln!(
                        "[m2-comp] `{}` (variant={variant}, nv={nv_mask:#x}) PROJECTED OK in {proj_ms} ms (boundaries={})",
                        contract.id.name(),
                        unit.stub_targets.len(),
                    );
                }
                return Ok(SubsetRunOutcome {
                    unit,
                    projected: true,
                    proj_ms,
                    fallback_ms: 0,
                    cache_hit: false,
                    label: format!("{}[v={variant},nv={nv_mask:#x}]", contract.id.name()),
                });
            }
            Err(proj_err) => {
                if profile_enabled(verbose) {
                    eprintln!(
                        "[m2-comp] `{}` (variant={variant}, nv={nv_mask:#x}) projection fallback: {proj_err}",
                        contract.id.name(),
                    );
                }
            }
        }
        let proj_ms = t_proj.elapsed().as_millis();
        let t_fb = Instant::now();
        let proj_spec = base_spec.project_nonvol_mask(nv_mask);
        let (unit, mod_blocks, mod_internals, _, cache_hit) = certify_declared_spec_unit_with_hit(
            pe,
            symbols,
            &table,
            &func_static_refs,
            &isr_cert,
            &proj_spec,
            (target_rip, variant, nv_mask),
            per_module_deadline_secs,
            inner_verbose,
        )
        .map_err(|e| {
            format!(
                "compositional module `{}` (rip={target_rip:#x}, variant={variant}, nv={nv_mask:#x}) failed: {e}",
                contract.id.name()
            )
        })?;
        let fallback_ms = t_fb.elapsed().as_millis();
        if verbose {
            eprintln!(
                "[m2-comp] `{}` (variant={variant}, nv={nv_mask:#x}) FALLBACK {} in {fallback_ms} ms (blocks={mod_blocks}, internals={mod_internals}, boundaries={})",
                contract.id.name(),
                if cache_hit { "CACHE HIT" } else { "OK" },
                unit.stub_targets.len(),
            );
        }
        Ok(SubsetRunOutcome {
            unit,
            projected: false,
            proj_ms,
            fallback_ms,
            cache_hit,
            label: format!("{}[v={variant},nv={nv_mask:#x},fb]", contract.id.name()),
        })
    };

    reset_cache_stats();
    let sched = run_compositional_scheduler(
        "m2",
        "m2-comp",
        max_workers,
        &table,
        &func_static_refs,
        &priorities,
        run_root,
        run_full,
        run_subset,
    )?;
    if verbose {
        let cs = cache_stats();
        eprintln!(
            "[m2-comp] cert-cache: {} hits ({} rebased), {} misses, {} rebase fallbacks",
            cs.hits, cs.rebased_hits, cs.misses, cs.rebase_failures,
        );
    }
    layout = sched.root.layout;
    let root_unit = sched.root.unit;
    let module_units = sched.module_units;
    let mut stats = sched.stats;

    // 3. Merge into one global `CertBundle` and verify through frozen `check_m2_bundle`!
    let (funcs, irq_idx_opt, merge_prep_ms, check_bundle_ms) =
        merge_compositional_safety_bundle_timed(pe, &layout, root_unit, module_units, isr_cert)?;
    stats.merge_prep_ms = merge_prep_ms;
    stats.check_bundle_ms = check_bundle_ms;
    stats.print(show_top);
    crate::witness::verify_post_synthesis_layout_witness(&layout, pe.rdata_base, &pe.rdata, false)?;
    crate::verify_no_reloc_touches_analysed_bytes(pe, "M2", &funcs)?;
    let irq_idx =
        irq_idx_opt.ok_or_else(|| "compositional merge: missing ISR index".to_string())? as usize;
    let (max_stack_bytes, critical_stack_path) =
        compute_certified_bundle_max_stack_bytes(&funcs, irq_idx)?;
    let stack_headroom_bytes = STEADY_STATE_STACK_BYTES.saturating_sub(max_stack_bytes);
    let unique_funcs = funcs
        .iter()
        .map(|f| f.entry_rip)
        .collect::<HashSet<u64>>()
        .len();
    let total_blocks: usize = funcs.iter().map(|f| f.blocks.len()).sum();
    let total_insts: usize = funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .map(|b| b.inst_hints.len() + 1)
        .sum();
    Ok((
        SafetyCertSummary {
            num_funcs: funcs.len(),
            unique_funcs,
            total_blocks,
            total_insts,
            max_stack_bytes,
            stack_headroom_bytes,
            critical_stack_path,
            run_network_rip: layout.run_network_rip,
            isr_entry_rip,
            indirect_branches,
        },
        layout,
        funcs,
        irq_idx_opt,
    ))
}

// ============================================================================
// Compositional Milestone M3 Verification (`verify_secrecy_compositional_on_pe*`)
// ============================================================================

/// Summary returned by compositional whole-kernel M3 verification.
#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct SecrecyCertSummary {
    pub num_funcs: usize,
    pub unique_funcs: usize,
    pub total_blocks: usize,
    pub total_insts: usize,
    pub num_release_points: usize,
    pub run_network_rip: u64,
    pub isr_entry_rip: u64,
    pub indirect_branches: usize,
}

/// Certify a single variant (`0` = primary, `1..` = `alt_specs[variant - 1]`) of an M3 module.
#[allow(clippy::too_many_arguments, dead_code)]
pub fn verify_secrecy_module_variant_with_table(
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    isr_m3_cert: &OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    module_id: BoundaryModuleId,
    variant: usize,
    deadline_secs: u64,
    verbose: bool,
) -> Result<(CompositionalUnitCert, usize, usize, u32), String> {
    let contract = table.lookup_by_id(module_id).ok_or_else(|| {
        format!(
            "module `{}` (`{}`) not present as a standalone symbol in binary (may be inlined)",
            module_id.name(),
            module_id.fn_suffix()
        )
    })?;
    let spec = contract.spec_variant(variant).ok_or_else(|| {
        format!(
            "unknown variant {variant} for module `{}`",
            module_id.name()
        )
    })?;
    certify_declared_secrecy_spec_unit(
        pe,
        symbols,
        table,
        func_static_refs,
        isr_cert,
        isr_m3_cert,
        rps,
        spec,
        (spec.entry_rip, variant, spec.preserved_nonvol_mask()),
        deadline_secs,
        verbose,
    )
}

/// Core reusable standalone M3 module certifier against a pre-built M3 `BoundaryContractTable`.
#[allow(clippy::too_many_arguments, dead_code)]
pub fn verify_secrecy_module_with_table(
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    isr_m3_cert: &OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    module_id: BoundaryModuleId,
    deadline_secs: u64,
    verbose: bool,
) -> Result<ModuleCertResult, String> {
    let t0 = Instant::now();
    let contract = table.lookup_by_id(module_id).ok_or_else(|| {
        format!(
            "module `{}` (`{}`) not present as a standalone symbol in binary (may be inlined)",
            module_id.name(),
            module_id.fn_suffix()
        )
    })?;
    let symbol_name = symbols
        .iter()
        .find(|(a, _)| *a == contract.entry_rip)
        .map(|(_, s)| s.clone())
        .unwrap_or_else(|| contract.fn_suffix.to_string());

    if module_id == BoundaryModuleId::IsrEoi {
        super::super::steady_state::verify_isr_standalone(pe, symbols)?;
        let pf = [isr_cert.clone()];
        let pm3 = [isr_m3_cert.clone()];
        let empty_stubs = HashSet::new();
        check_partial_secrecy_bundle(
            pe.code_base,
            &pe.code,
            pe.rdata_base,
            &pe.rdata,
            rps,
            &pf,
            &pm3,
            &empty_stubs,
            &[None],
        )?;
        let elapsed_ms = t0.elapsed().as_millis();
        let unit = CompositionalUnitCert {
            key: (isr_cert.entry_rip, 0, 0),
            name: isr_cert.name.clone(),
            root_cert: isr_cert.clone(),
            internal_callees: HashMap::new(),
            stub_targets: HashMap::new(),
            local_isr_idx: None,
            boundary_calls: Vec::new(),
            declared_spec: Some(contract.spec.clone()),
            m3_root_cert: Some(isr_m3_cert.clone()),
            m3_internal_callees: HashMap::new(),
        };
        return Ok(ModuleCertResult {
            module_id,
            symbol_name,
            entry_rip: isr_cert.entry_rip,
            elapsed_ms,
            blocks: isr_cert.blocks.len(),
            internal_funcs: 0,
            declared_stack_bytes: 8,
            observed_stack_bytes: 8,
            boundary_calls: Vec::new(),
            unit,
            alt_units: Vec::new(),
        });
    }

    let certify_variant = |variant: usize, spec: &DeclaredFnSpec| {
        certify_declared_secrecy_spec_unit(
            pe,
            symbols,
            table,
            func_static_refs,
            isr_cert,
            isr_m3_cert,
            rps,
            spec,
            (spec.entry_rip, variant, spec.preserved_nonvol_mask()),
            deadline_secs,
            verbose,
        )
    };

    let (unit, mut total_blocks, mut internal_funcs, mut observed_stack_bytes) =
        certify_variant(0, &contract.spec)?;
    let mut all_boundary_calls = unit.boundary_calls.clone();
    let mut alt_units = Vec::new();
    for (ai, alt_spec) in contract.alt_specs.iter().enumerate() {
        let (au, ab, ai_f, aobs) = certify_variant(ai + 1, alt_spec)?;
        total_blocks += ab;
        internal_funcs += ai_f;
        observed_stack_bytes = observed_stack_bytes.max(aobs);
        all_boundary_calls.extend(au.boundary_calls.iter().cloned());
        alt_units.push(au);
    }

    Ok(ModuleCertResult {
        module_id,
        symbol_name,
        entry_rip: contract.entry_rip,
        elapsed_ms: t0.elapsed().as_millis(),
        blocks: total_blocks,
        internal_funcs,
        declared_stack_bytes: contract.max_stack_bytes,
        observed_stack_bytes,
        boundary_calls: all_boundary_calls,
        unit,
        alt_units,
    })
}

#[allow(clippy::too_many_arguments)]
fn certify_secrecy_root_unit_with_tag(
    pe: &PeSections,
    symbols: &[(u64, String)],
    layout: &mut OwnedSteadyStateLayout,
    ret_addr_node: u16,
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    isr_m3_cert: &OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    root_name: &str,
    cache_tag: &[u8],
    nic_base: u64,
    deadline_secs: u64,
    max_total_steps: usize,
    verbose: bool,
) -> Result<(CompositionalUnitCert, usize, usize, u32, u32, bool), String> {
    let declared_stack = ((layout.stack_top - 8)
        - match layout.func_nodes[layout.regions[0].base_node as usize] {
            SymNode::Const(b) => b,
            _ => 0,
        }) as u32;
    let use_cache = cache_enabled(false);
    let cache_entry = if use_cache {
        Some(build_layout_cache_key_and_manifest(
            cache_tag,
            pe,
            symbols,
            table,
            isr_cert.entry_rip,
            layout,
            Some(rps),
        ))
    } else {
        None
    };
    if let Some((ref key, ref manifest)) = cache_entry {
        let dir = cache_dir();
        if let Some((unit, was_rebased)) =
            load_and_rebase_cached_unit(&dir, key, manifest, (layout.run_network_rip, 0, 0), None)
        {
            if reconstruct_and_check_cached_secrecy_unit(
                pe,
                table,
                isr_cert,
                isr_m3_cert,
                rps,
                &unit,
            )
            .is_ok()
                && verify_cached_root_matches_layout(pe, layout, &unit.root_cert, true).is_ok()
            {
                record_cache_hit(was_rebased);
                let total_blocks = unit.root_cert.blocks.len()
                    + unit
                        .internal_callees
                        .values()
                        .map(|f| f.blocks.len())
                        .sum::<usize>();
                let internal_funcs = unit.internal_callees.len();
                let obs = compute_observed_stack_bytes(
                    &unit.root_cert,
                    &unit.boundary_calls,
                    declared_stack,
                );
                layout.func_nodes = unit.root_cert.func_nodes.clone();
                layout.region_invs = unit.root_cert.region_invs.clone();
                return Ok((
                    unit,
                    total_blocks,
                    internal_funcs,
                    obs,
                    declared_stack,
                    true,
                ));
            }
        }
        record_cache_miss();
    }
    let mut builder = BundleBuilder::new(pe.code_base, &pe.code, pe.rdata_base, &pe.rdata, symbols);
    builder.set_deadline_secs(deadline_secs);
    builder.max_total_steps = max_total_steps;
    let isr_postorder_idx = builder.postorder_callees.len();
    builder.postorder_callees.push(OwnedCertifiedFunc::new(
        isr_cert.clone(),
        Some(isr_m3_cert.clone()),
    ));
    builder.m2 = Some(SafetyExplorerConfig {
        stack_top: layout.stack_top,
        nic_base,
        isr_entry_rip: isr_cert.entry_rip,
        isr_postorder_idx,
        isr_scratch_bytes: 8,
        single_trace_pub_rng: false,
        verbose,
        func_static_refs: func_static_refs.clone(),
    });
    builder.m3 = Some(SecrecyExplorerConfig::new(rps.to_vec()));
    builder.m2_contracts = Some(table.clone());
    builder.active_contract_root_rip = Some(layout.run_network_rip);

    let root_dag = SymDag::from_nodes(layout.num_func_vars, layout.func_nodes.clone());
    let (root_cert, root_m3_cert) = builder.certify_secrecy_function(
        root_name.to_string(),
        layout.run_network_rip,
        root_dag,
        ret_addr_node,
        layout.preconditions.clone(),
        layout.regions.clone(),
        layout.region_invs.clone(),
        layout.entry_core,
        layout.entry_overrides.clone(),
    )?;
    layout.func_nodes = root_cert.func_nodes.clone();
    layout.region_invs = root_cert.region_invs.clone();
    let root_obs =
        compute_observed_stack_bytes(&root_cert, &builder.boundary_calls, declared_stack);
    let (root_unit, total_blocks, internal_funcs, unit_obs) = finalize_compositional_secrecy_unit(
        pe,
        builder,
        root_cert,
        root_m3_cert,
        rps,
        (layout.run_network_rip, 0, 0),
        None,
    )?;
    if let Some((ref key, ref manifest)) = cache_entry {
        let dir = cache_dir();
        let _ = write_cached_unit(&dir, key, &root_unit, manifest);
    }
    Ok((
        root_unit,
        total_blocks,
        internal_funcs,
        unit_obs.max(root_obs),
        declared_stack,
        false,
    ))
}

#[allow(clippy::too_many_arguments)]
fn certify_secrecy_run_network_root_unit(
    pe: &PeSections,
    symbols: &[(u64, String)],
    layout: &mut OwnedSteadyStateLayout,
    ret_addr_node: u16,
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    isr_m3_cert: &OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    deadline_secs: u64,
    max_total_steps: usize,
    verbose: bool,
) -> Result<(CompositionalUnitCert, usize, usize, u32, u32, bool), String> {
    certify_secrecy_root_unit_with_tag(
        pe,
        symbols,
        layout,
        ret_addr_node,
        table,
        func_static_refs,
        isr_cert,
        isr_m3_cert,
        rps,
        "run_network",
        b"M3_ROOT",
        table.placement.nic_base,
        deadline_secs,
        max_total_steps,
        verbose,
    )
}

/// Certify `run_network` root (`L3`) standalone in M3 mode against a pre-built `BoundaryContractTable`,
/// stopping as opaque contracts at every declared L0/L1/L2 boundary.
#[allow(clippy::too_many_arguments, dead_code)]
pub fn verify_secrecy_run_network_root_with_table(
    pe: &PeSections,
    symbols: &[(u64, String)],
    table: &BoundaryContractTable,
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_cert: &OwnedFuncCert,
    isr_m3_cert: &OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    sentinel_rip: u64,
    deadline_secs: u64,
    verbose: bool,
) -> Result<(u64, u128, usize, usize, u32, u32, Vec<BoundaryCallEdge>), String> {
    let t0 = Instant::now();
    let (mut layout, ret_addr_node) =
        build_secrecy_steady_state_layout_with_ret(pe, symbols, sentinel_rip, table.placement)?;
    let (root_unit, total_blocks, internal_funcs, observed_stack, declared_stack, _) =
        certify_secrecy_run_network_root_unit(
            pe,
            symbols,
            &mut layout,
            ret_addr_node,
            table,
            func_static_refs,
            isr_cert,
            isr_m3_cert,
            rps,
            deadline_secs,
            10_000_000,
            verbose,
        )?;
    Ok((
        layout.run_network_rip,
        t0.elapsed().as_millis(),
        total_blocks,
        internal_funcs,
        observed_stack,
        declared_stack,
        root_unit.boundary_calls,
    ))
}

/// Compositional whole-kernel M3 verification using `DEFAULT_STEADY_STATE_SENTINEL_RIP` and
/// `UWS_M3_MODULE_TIMEOUT_SECS` (defaulting to `DEFAULT_MODULE_DEADLINE_SECS`).
#[allow(dead_code)]
pub fn verify_secrecy_compositional_on_pe(
    pe: &PeSections,
    symbols: &[(u64, String)],
) -> Result<SecrecyCertSummary, String> {
    let deadline_secs = secrecy_module_timeout_secs()?;
    verify_secrecy_compositional_on_pe_opts(
        pe,
        symbols,
        DEFAULT_STEADY_STATE_SENTINEL_RIP,
        deadline_secs,
        false,
    )
}

#[allow(dead_code)]
pub fn verify_secrecy_compositional_on_pe_opts(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
) -> Result<SecrecyCertSummary, String> {
    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    verify_secrecy_compositional_on_pe_at(
        pe,
        symbols,
        sentinel_rip,
        per_module_deadline_secs,
        verbose,
        placement,
    )
}

#[allow(dead_code)]
pub fn verify_secrecy_compositional_on_pe_at(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
    placement: SteadyStatePlacement,
) -> Result<SecrecyCertSummary, String> {
    let globals = collect_steady_state_globals(symbols)?;
    super::super::steady_state::verify_isr_standalone(pe, symbols)?;
    let isr_cert = build_uws_irq_eoi_isr_cert(pe, symbols)?;
    let isr_m3_cert = build_uws_irq_eoi_isr_release_cert(&isr_cert);
    let (layout, ret_addr_node) =
        build_secrecy_steady_state_layout_with_ret(pe, symbols, sentinel_rip, placement)?;
    let resolved_rps = resolve_secrecy_release_points(pe, symbols)?;
    enforce_secrecy_policy_gate(pe, symbols, &layout, &resolved_rps)?;
    let rps: Vec<ReleasePointSpec> = resolved_rps.iter().map(|r| r.spec).collect();
    verify_secrecy_compositional_root_inner(
        pe,
        symbols,
        &globals,
        layout,
        ret_addr_node,
        isr_cert,
        isr_m3_cert,
        &rps,
        placement,
        "serve_loop",
        "run_network",
        b"M3_ROOT",
        placement.nic_base,
        false,
        per_module_deadline_secs,
        verbose,
    )
}

/// Compositional whole-kernel M3 verification for `--features pod-vault`, proving BOTH:
/// - **Root A (`frontend_serve_loop`)**: `LIVE_TLS_CFG` (`LongTermKeyVault`) completely omitted
///   from the layout, proving 0 vault bytes are readable or writable on Core `2p`.
/// - **Root B (`pod_vault_worker_loop`)**: NIC/MMIO/`LIVE_NET`/`BUFFERS`/`{RX,TX}_QUEUE_MEM`/
///   `SG_TX_HDRS` completely omitted from the layout, proving 0 network-parser or NIC bytes are
///   readable or writable on Core `2p + 1`, while enforcing M3 secrecy modulo `RP-1..RP-8`.
#[allow(dead_code)]
pub fn verify_pod_vault_secrecy_compositional_on_pe_opts(
    pe: &PeSections,
    symbols: &[(u64, String)],
    sentinel_rip: u64,
    per_module_deadline_secs: u64,
    verbose: bool,
) -> Result<(SecrecyCertSummary, SecrecyCertSummary), String> {
    let placement = SteadyStatePlacement::from_kernel_map(symbols)?;
    let fe_globals = collect_frontend_globals(symbols)?;
    let vault_globals = collect_pod_vault_globals(symbols)?;
    super::super::steady_state::verify_isr_standalone(pe, symbols)?;
    let isr_cert = build_uws_irq_eoi_isr_cert(pe, symbols)?;
    let isr_m3_cert = build_uws_irq_eoi_isr_release_cert(&isr_cert);

    let (fe_layout, fe_ret_node) =
        build_frontend_secrecy_layout_with_ret(pe, symbols, sentinel_rip, placement)?;
    let (vault_layout, vault_ret_node) =
        build_pod_vault_secrecy_layout_with_ret(pe, symbols, sentinel_rip, placement)?;
    let resolved_rps = resolve_pod_vault_release_points(pe, symbols)?;
    enforce_pod_vault_secrecy_policy_gate(pe, symbols, &fe_layout, &vault_layout, &resolved_rps)?;
    let rps: Vec<ReleasePointSpec> = resolved_rps.iter().map(|r| r.spec).collect();

    let fe_summary = verify_secrecy_compositional_root_inner(
        pe,
        symbols,
        &fe_globals,
        fe_layout,
        fe_ret_node,
        isr_cert.clone(),
        isr_m3_cert.clone(),
        &rps,
        placement,
        "frontend_serve_loop",
        "frontend_serve_loop",
        b"M3_PV_FE_ROOT",
        placement.nic_base,
        true,
        per_module_deadline_secs,
        verbose,
    )?;

    let vault_summary = verify_secrecy_compositional_root_inner(
        pe,
        symbols,
        &vault_globals,
        vault_layout,
        vault_ret_node,
        isr_cert,
        isr_m3_cert,
        &rps,
        placement,
        "pod_vault_worker_loop",
        "pod_vault_worker_loop",
        b"M3_PV_VAULT_ROOT",
        0,
        true,
        per_module_deadline_secs,
        verbose,
    )?;

    Ok((fe_summary, vault_summary))
}

#[allow(clippy::too_many_arguments)]
fn verify_secrecy_compositional_root_inner(
    pe: &PeSections,
    symbols: &[(u64, String)],
    globals: &[StaticGlobalRegion],
    mut layout: OwnedSteadyStateLayout,
    ret_addr_node: u16,
    isr_cert: OwnedFuncCert,
    isr_m3_cert: OwnedFuncReleaseCert,
    rps: &[ReleasePointSpec],
    placement: SteadyStatePlacement,
    root_sym: &str,
    root_cert_name: &str,
    root_cache_tag: &[u8],
    nic_base_cfg: u64,
    only_reachable_from_root: bool,
    per_module_deadline_secs: u64,
    verbose: bool,
) -> Result<SecrecyCertSummary, String> {
    let isr_entry_rip = isr_cert.entry_rip;
    let (base_static_refs, indirect_branches) =
        compute_transitive_static_refs(pe, symbols, layout.run_network_rip, globals)?;
    if indirect_branches > 0 {
        return Err(format!(
            "M3 CFI gate failed: {indirect_branches} indirect branches in `{root_sym}` steady-state graph"
        ));
    }
    let func_static_refs = expand_secrecy_static_refs(&base_static_refs, globals)?;

    let table = if only_reachable_from_root {
        super::registry::build_for_kernel_with_root(
            pe,
            symbols,
            globals,
            &func_static_refs,
            isr_entry_rip,
            placement,
            true,
            root_sym,
            true,
        )?
    } else {
        super::registry::build_for_kernel_secrecy(
            pe,
            symbols,
            globals,
            &func_static_refs,
            isr_entry_rip,
            placement,
        )?
    };

    let inner_verbose = verbose && std::env::var_os("M3_VERBOSE").is_some();
    let show_top = profile_enabled(verbose);
    let priorities = compute_module_priorities(pe, &table);
    let max_workers = std::env::var("UWS_M3_WORKERS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .or_else(|| {
            std::env::var("UWS_M2_WORKERS")
                .ok()
                .and_then(|v| v.parse::<usize>().ok())
                .filter(|&n| n >= 1)
        })
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4)
        });

    let layout_template = &layout;
    let run_root = || -> Result<RootRunOutcome, String> {
        let t_root = Instant::now();
        let mut root_layout = layout_template.clone();
        let (unit, blocks, internals, _, _, cache_hit) = certify_secrecy_root_unit_with_tag(
            pe,
            symbols,
            &mut root_layout,
            ret_addr_node,
            &table,
            &func_static_refs,
            &isr_cert,
            &isr_m3_cert,
            rps,
            root_cert_name,
            root_cache_tag,
            nic_base_cfg,
            per_module_deadline_secs * 2,
            10_000_000,
            inner_verbose,
        )?;
        let elapsed_ms = t_root.elapsed().as_millis();
        if verbose {
            eprintln!(
                "[m3-comp] root `{root_sym}` {} in {elapsed_ms} ms (blocks={blocks}, internals={internals}, boundaries={})",
                if cache_hit { "CACHE HIT" } else { "OK" },
                unit.stub_targets.len(),
            );
        }
        Ok(RootRunOutcome {
            unit,
            layout: root_layout,
            elapsed_ms,
            cache_hit,
        })
    };

    let run_full = |target_rip: u64,
                    variant: usize,
                    full_nv: u16|
     -> Result<FullRunOutcome, String> {
        let contract = table.lookup_by_rip(target_rip).ok_or_else(|| {
            format!("compositional M3 merge: unknown boundary RIP {target_rip:#x}")
        })?;
        let base_spec = contract.spec_variant(variant).ok_or_else(|| {
            format!(
                "compositional M3 merge: unknown variant {variant} for `{}` @ {target_rip:#x}",
                contract.id.name()
            )
        })?;
        let t_mod = Instant::now();
        let (unit, mod_blocks, mod_internals, _, cache_hit) =
            certify_declared_secrecy_spec_unit_with_hit(
                pe,
                symbols,
                &table,
                &func_static_refs,
                &isr_cert,
                &isr_m3_cert,
                rps,
                base_spec,
                (target_rip, variant, full_nv),
                per_module_deadline_secs,
                inner_verbose,
            )
            .map_err(|e| {
                format!(
                    "compositional M3 module `{}` (rip={target_rip:#x}, variant={variant}, nv={full_nv:#x}) failed: {e}",
                    contract.id.name()
                )
            })?;
        let elapsed_ms = t_mod.elapsed().as_millis();
        if verbose {
            eprintln!(
                "[m3-comp] `{}` (variant={variant}, nv={full_nv:#x}) {} in {elapsed_ms} ms (blocks={mod_blocks}, internals={mod_internals}, boundaries={})",
                contract.id.name(),
                if cache_hit { "CACHE HIT" } else { "OK" },
                unit.stub_targets.len(),
            );
        }
        Ok(FullRunOutcome {
            unit,
            elapsed_ms,
            cache_hit,
            label: format!("{}[v={variant},nv={full_nv:#x}]", contract.id.name()),
        })
    };

    let run_subset = |target_rip: u64,
                      variant: usize,
                      nv_mask: u16,
                      full_unit: &Arc<CompositionalUnitCert>|
     -> Result<SubsetRunOutcome, String> {
        let contract = table.lookup_by_rip(target_rip).unwrap();
        let base_spec = contract.spec_variant(variant).unwrap();
        let t_proj = Instant::now();
        match uws_ct_explorer::contracts::project_nv::try_project_secrecy_unit_nonvol_mask(
            pe,
            &table,
            &isr_cert,
            &isr_m3_cert,
            rps,
            full_unit,
            base_spec,
            nv_mask,
        ) {
            Ok(unit) => {
                let proj_ms = t_proj.elapsed().as_millis();
                if verbose {
                    eprintln!(
                        "[m3-comp] `{}` (variant={variant}, nv={nv_mask:#x}) PROJECTED OK in {proj_ms} ms (boundaries={})",
                        contract.id.name(),
                        unit.stub_targets.len(),
                    );
                }
                return Ok(SubsetRunOutcome {
                    unit,
                    projected: true,
                    proj_ms,
                    fallback_ms: 0,
                    cache_hit: false,
                    label: format!("{}[v={variant},nv={nv_mask:#x}]", contract.id.name()),
                });
            }
            Err(proj_err) => {
                if profile_enabled(verbose) {
                    eprintln!(
                        "[m3-comp] `{}` (variant={variant}, nv={nv_mask:#x}) projection fallback: {proj_err}",
                        contract.id.name(),
                    );
                }
            }
        }
        let proj_ms = t_proj.elapsed().as_millis();
        let t_fb = Instant::now();
        let proj_spec = base_spec.project_nonvol_mask(nv_mask);
        let (unit, mod_blocks, mod_internals, _, cache_hit) =
            certify_declared_secrecy_spec_unit_with_hit(
                pe,
                symbols,
                &table,
                &func_static_refs,
                &isr_cert,
                &isr_m3_cert,
                rps,
                &proj_spec,
                (target_rip, variant, nv_mask),
                per_module_deadline_secs,
                inner_verbose,
            )
            .map_err(|e| {
                format!(
                    "compositional M3 module `{}` (rip={target_rip:#x}, variant={variant}, nv={nv_mask:#x}) failed: {e}",
                    contract.id.name()
                )
            })?;
        let fallback_ms = t_fb.elapsed().as_millis();
        if verbose {
            eprintln!(
                "[m3-comp] `{}` (variant={variant}, nv={nv_mask:#x}) FALLBACK {} in {fallback_ms} ms (blocks={mod_blocks}, internals={mod_internals}, boundaries={})",
                contract.id.name(),
                if cache_hit { "CACHE HIT" } else { "OK" },
                unit.stub_targets.len(),
            );
        }
        Ok(SubsetRunOutcome {
            unit,
            projected: false,
            proj_ms,
            fallback_ms,
            cache_hit,
            label: format!("{}[v={variant},nv={nv_mask:#x},fb]", contract.id.name()),
        })
    };

    reset_cache_stats();
    let sched = run_compositional_scheduler(
        "m3",
        "m3-comp",
        max_workers,
        &table,
        &func_static_refs,
        &priorities,
        run_root,
        run_full,
        run_subset,
    )?;
    if verbose {
        let cs = cache_stats();
        eprintln!(
            "[m3-comp] cert-cache: {} hits ({} rebased), {} misses, {} rebase fallbacks",
            cs.hits, cs.rebased_hits, cs.misses, cs.rebase_failures,
        );
    }
    layout = sched.root.layout;
    let root_unit = sched.root.unit;
    let module_units = sched.module_units;
    let mut stats = sched.stats;

    let (funcs, _m3_funcs, _irq_idx_opt, merge_prep_ms, check_bundle_ms) =
        merge_compositional_secrecy_bundle_timed(
            pe,
            &layout,
            rps,
            root_unit,
            module_units,
            isr_cert,
            isr_m3_cert,
        )?;
    stats.merge_prep_ms = merge_prep_ms;
    stats.check_bundle_ms = check_bundle_ms;
    stats.print(show_top);
    crate::witness::verify_post_synthesis_layout_witness(&layout, pe.rdata_base, &pe.rdata, true)?;
    crate::verify_no_reloc_touches_analysed_bytes(pe, "M3", &funcs)?;
    let unique_funcs = funcs
        .iter()
        .map(|f| f.entry_rip)
        .collect::<HashSet<u64>>()
        .len();
    let total_blocks: usize = funcs.iter().map(|f| f.blocks.len()).sum();
    let total_insts: usize = funcs
        .iter()
        .flat_map(|f| f.blocks.iter())
        .map(|b| b.inst_hints.len() + 1)
        .sum();
    Ok(SecrecyCertSummary {
        num_funcs: funcs.len(),
        unique_funcs,
        total_blocks,
        total_insts,
        num_release_points: rps.len(),
        run_network_rip: layout.run_network_rip,
        isr_entry_rip,
        indirect_branches,
    })
}
