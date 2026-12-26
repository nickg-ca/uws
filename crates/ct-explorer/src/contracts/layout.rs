//! Declarative `ContractSpecBuilder` for constructing Verus-WF `DeclaredFnSpec`s.

use uws_x86_ct::isa::model::Width;
use uws_x86_ct::symbolic::cert::PubMemRange;
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, Constraint, MemRegionSpec, ProofRule, RegionDefault, RegionKind,
    RegionValInv, RegionValInvKind, SymFlags, SymNode, TrackedMemByte, VerifiedStep,
    regions_may_overlap_exec,
};
use uws_x86_ct::symbolic::step::SymCoreState;

use super::types::{DeclaredFnSpec, WIN64_NONVOLATILE_REGS};
use crate::explorer::{OwnedAltExitSpec, prove_all_func_regions_valid};
use uws_ct_dag::dag::{
    ProofCtx, REG_RAX, REG_RDX, REG_RSP, SymDag, abs_word_const, abs_word_from_node,
    write_reg_local,
};
use uws_ct_dag::pe::STEADY_STATE_STACK_BYTES;

// ============================================================================
// Declarative `ContractSpecBuilder`
// ============================================================================

/// Ergonomic builder for constructing Verus-WF `DeclaredFnSpec`s (used by both
/// real kernel module contracts and synthetic compositional tests).
#[derive(Clone)]
pub struct ContractSpecBuilder {
    #[allow(dead_code)]
    m3_mode: bool,
    name: String,
    entry_rip: u64,
    expected_irq_rip: Option<u64>,
    stack_top: u64,
    max_stack_bytes: u32,
    pub dag: SymDag,
    ret_addr_node: u16,
    sb_node: u16,
    rsp_entry_node: u16,
    rsp_exit_node: u16,
    total_stack_node: u16,
    regions: Vec<MemRegionSpec>,
    region_invs: Vec<RegionValInv>,
    preconditions: Vec<Constraint>,
    entry_regs: [AbsByte; 128],
    entry_flags: SymFlags,
    entry_overrides: Vec<TrackedMemByte>,
    exit_regs: [AbsByte; 128],
    exit_flags: SymFlags,
    exit_overrides: Vec<TrackedMemByte>,
    postconditions: Vec<Constraint>,
    alt_exit: Option<OwnedAltExitSpec>,
    entry_pub_ranges: Vec<PubMemRange>,
    exit_pub_ranges: Vec<PubMemRange>,
    alt_exit_pub_ranges: Vec<PubMemRange>,
    alt_exit_untouched_regions: u64,
    entry_frozen: Option<(u16, u16, Vec<VerifiedStep>)>,
}

impl ContractSpecBuilder {
    #[allow(dead_code)]
    pub fn new(
        name: impl Into<String>,
        entry_rip: u64,
        expected_irq_rip: Option<u64>,
        stack_top: u64,
        max_stack_bytes: u32,
        stack_arg_win_len: u64,
    ) -> Self {
        Self::new_with_mode(
            name,
            entry_rip,
            expected_irq_rip,
            stack_top,
            max_stack_bytes,
            stack_arg_win_len,
            false,
        )
    }

    pub fn new_with_mode(
        name: impl Into<String>,
        entry_rip: u64,
        expected_irq_rip: Option<u64>,
        stack_top: u64,
        max_stack_bytes: u32,
        stack_arg_win_len: u64,
        m3_mode: bool,
    ) -> Self {
        let mut dag = SymDag::new(0);
        // Pre-intern `Const(0)` and `Const(1)` matching `certify_function_inner`.
        let _c0 = dag.const_u64(0);
        let _c1 = dag.const_u64(1);

        let v_ret = dag.alloc_var();
        let ret_addr_node = dag.var(v_ret);
        let v_sb = dag.alloc_var();
        let sb_node = dag.var(v_sb);

        let frame_len_n = dag.const_u64(max_stack_bytes as u64);
        let rsp_entry_node = dag.addr_offset(sb_node, max_stack_bytes as u64);
        let eight_n = dag.const_u64(8);
        let args_base_n = dag.addr_offset(sb_node, (max_stack_bytes as u64) + 8);
        let args_len_n = dag.const_u64(stack_arg_win_len);
        let total_stack = (max_stack_bytes as u64) + 8 + stack_arg_win_len;
        let total_stack_node = dag.const_u64(total_stack);

        let non_isr_floor = (stack_top - STEADY_STATE_STACK_BYTES) + 128;
        let floor_c = dag.const_u64(non_isr_floor);
        let max_sb_c = dag.const_u64(stack_top.saturating_sub(max_stack_bytes as u64));

        let def_stack = if m3_mode {
            RegionDefault::Secret
        } else {
            RegionDefault::PubUnknown
        };
        let regions = vec![
            MemRegionSpec {
                kind: RegionKind::StackFrame,
                base_node: sb_node,
                len_node: frame_len_n,
                default_class: def_stack,
                is_sink: false,
                is_dma: false,
            },
            MemRegionSpec {
                kind: RegionKind::StackRetAddr {
                    ret_node: ret_addr_node,
                },
                base_node: rsp_entry_node,
                len_node: eight_n,
                default_class: RegionDefault::Secret,
                is_sink: false,
                is_dma: false,
            },
            MemRegionSpec {
                kind: RegionKind::StackArgRo,
                base_node: args_base_n,
                len_node: args_len_n,
                default_class: def_stack,
                is_sink: false,
                is_dma: false,
            },
        ];

        let preconditions = vec![
            Constraint::NoOverflowAdd {
                a: sb_node,
                b: total_stack_node,
            },
            Constraint::Ule {
                a: floor_c,
                b: sb_node,
            },
            Constraint::Ule {
                a: sb_node,
                b: max_sb_c,
            },
        ];

        // Pre-intern & normalize `rsp_entry + 8` matching `certify_function_inner` lines 738-743!
        let raw_exit_rsp = dag.addr_offset(rsp_entry_node, 8);
        let mut tmp_ctx = ProofCtx::new(preconditions.clone());
        tmp_ctx.import_premises_and_saturate(&mut dag);
        let (rsp_exit_node, _) = tmp_ctx.normalize_node(&mut dag, raw_exit_rsp);

        let mut entry_regs = [AbsByte::Secret; 128];
        let mut exit_regs = [AbsByte::Secret; 128];
        write_reg_local(
            &mut entry_regs,
            REG_RSP,
            Width::W64,
            true,
            abs_word_from_node(rsp_entry_node),
        );
        write_reg_local(
            &mut exit_regs,
            REG_RSP,
            Width::W64,
            true,
            abs_word_from_node(rsp_exit_node),
        );

        let entry_flags = SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        };
        let exit_flags = entry_flags;

        Self {
            m3_mode,
            name: name.into(),
            entry_rip,
            expected_irq_rip,
            stack_top,
            max_stack_bytes,
            dag,
            ret_addr_node,
            sb_node,
            rsp_entry_node,
            rsp_exit_node,
            total_stack_node,
            regions,
            region_invs: Vec::new(),
            preconditions,
            entry_regs,
            entry_flags,
            entry_overrides: Vec::new(),
            exit_regs,
            exit_flags,
            exit_overrides: Vec::new(),
            postconditions: Vec::new(),
            alt_exit: None,
            entry_pub_ranges: Vec::new(),
            exit_pub_ranges: Vec::new(),
            alt_exit_pub_ranges: Vec::new(),
            alt_exit_untouched_regions: 0,
            entry_frozen: None,
        }
    }

    pub fn alloc_scalar_var(&mut self) -> u16 {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        let v = self.dag.alloc_var();
        self.dag.var(v)
    }

    pub fn add_precond(&mut self, c: Constraint) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        if !self.preconditions.contains(&c) {
            self.preconditions.push(c);
        }
    }

    pub fn add_rdata_region(&mut self, rdata_base: u64, rdata_len: u64) -> Option<u8> {
        if rdata_len == 0 {
            return None;
        }
        Some(self.add_static_region(
            RegionKind::ImageRdata,
            rdata_base,
            rdata_len,
            RegionDefault::Secret,
            false,
            false,
        ))
    }

    pub fn add_rdata_regions_secrecy(&mut self, parts: &[(RegionKind, u64, u64)]) {
        for &(kind, base, len) in parts {
            if len > 0 {
                self.add_static_region(kind, base, len, RegionDefault::Secret, false, false);
            }
        }
    }

    pub fn add_static_region(
        &mut self,
        kind: RegionKind,
        base: u64,
        len: u64,
        default_class: RegionDefault,
        is_sink: bool,
        is_dma: bool,
    ) -> u8 {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        let b = self.dag.const_u64(base);
        let l = self.dag.const_u64(len);
        self.add_precond(Constraint::Disjoint {
            b1: self.sb_node,
            l1: self.total_stack_node,
            b2: b,
            l2: l,
        });
        let existing_disj: Vec<(u16, u16)> = self.regions[3..]
            .iter()
            .filter(|existing| {
                !regions_may_overlap_exec(existing.kind, kind)
                    && (self.dag.const_of(existing.base_node).is_none()
                        || self.dag.const_of(existing.len_node).is_none())
            })
            .map(|existing| (existing.base_node, existing.len_node))
            .collect();
        for (eb, el) in existing_disj {
            self.add_precond(Constraint::Disjoint {
                b1: eb,
                l1: el,
                b2: b,
                l2: l,
            });
        }
        let idx = self.regions.len() as u8;
        self.regions.push(MemRegionSpec {
            kind,
            base_node: b,
            len_node: l,
            default_class,
            is_sink,
            is_dma,
        });
        idx
    }

    pub fn add_dynamic_region_const_len(
        &mut self,
        kind: RegionKind,
        len: u64,
        default_class: RegionDefault,
    ) -> (u8, u16) {
        self.add_dynamic_region_const_len_with_sink(kind, len, default_class, false)
    }

    pub fn add_dynamic_region_const_len_with_sink(
        &mut self,
        kind: RegionKind,
        len: u64,
        default_class: RegionDefault,
        is_sink: bool,
    ) -> (u8, u16) {
        let len_n = self.dag.const_u64(len);
        self.add_dynamic_region_len_node_with_sink(kind, len_n, default_class, is_sink)
    }

    pub fn add_dynamic_region_len_node(
        &mut self,
        kind: RegionKind,
        len_node: u16,
        default_class: RegionDefault,
    ) -> (u8, u16) {
        self.add_dynamic_region_len_node_with_sink(kind, len_node, default_class, false)
    }

    pub fn add_dynamic_region_len_node_with_sink(
        &mut self,
        kind: RegionKind,
        len_node: u16,
        default_class: RegionDefault,
        is_sink: bool,
    ) -> (u8, u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        let v_ptr = self.dag.alloc_var();
        let base_node = self.dag.var(v_ptr);
        let idx = self.push_region_with_disjoint(base_node, kind, len_node, default_class, is_sink);
        (idx, base_node)
    }

    pub fn add_derived_region_const_len(
        &mut self,
        base_node: u16,
        kind: RegionKind,
        len: u64,
        default_class: RegionDefault,
    ) -> u8 {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        let len_node = self.dag.const_u64(len);
        self.push_region_with_disjoint(base_node, kind, len_node, default_class, false)
    }

    fn push_region_with_disjoint(
        &mut self,
        base_node: u16,
        kind: RegionKind,
        len_node: u16,
        default_class: RegionDefault,
        is_sink: bool,
    ) -> u8 {
        self.add_precond(Constraint::RegionValid {
            base: base_node,
            len: len_node,
        });
        self.add_precond(Constraint::NoOverflowAdd {
            a: base_node,
            b: len_node,
        });
        self.add_precond(Constraint::Disjoint {
            b1: self.sb_node,
            l1: self.total_stack_node,
            b2: base_node,
            l2: len_node,
        });
        let existing_disj: Vec<(u16, u16)> = self.regions[3..]
            .iter()
            .filter(|existing| !regions_may_overlap_exec(existing.kind, kind))
            .map(|existing| (existing.base_node, existing.len_node))
            .collect();
        for (eb, el) in existing_disj {
            self.add_precond(Constraint::Disjoint {
                b1: eb,
                l1: el,
                b2: base_node,
                l2: len_node,
            });
        }
        let idx = self.regions.len() as u8;
        self.regions.push(MemRegionSpec {
            kind,
            base_node,
            len_node,
            default_class,
            is_sink,
            is_dma: false,
        });
        idx
    }

    pub fn add_region_inv(&mut self, inv: RegionValInv) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        self.region_invs.push(inv);
    }

    pub fn set_entry_reg_node(&mut self, reg: u8, node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        write_reg_local(
            &mut self.entry_regs,
            reg,
            Width::W64,
            true,
            abs_word_from_node(node),
        );
    }

    pub fn set_entry_reg_const(&mut self, reg: u8, val: u64) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        write_reg_local(
            &mut self.entry_regs,
            reg,
            Width::W64,
            true,
            abs_word_const(val),
        );
    }

    pub fn set_entry_reg_u32_node(&mut self, reg: u8, node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        let base = (reg as usize) * 8;
        for k in 0..4u8 {
            self.entry_regs[base + (k as usize)] = AbsByte::PubExpr { node, byte_idx: k };
        }
        for k in 4..8usize {
            self.entry_regs[base + k] = AbsByte::Secret;
        }
    }

    pub fn set_entry_reg_u16_node(&mut self, reg: u8, node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        let base = (reg as usize) * 8;
        for k in 0..2u8 {
            self.entry_regs[base + (k as usize)] = AbsByte::PubExpr { node, byte_idx: k };
        }
        for k in 2..8usize {
            self.entry_regs[base + k] = AbsByte::Secret;
        }
    }

    pub fn set_entry_reg_u8_node(&mut self, reg: u8, node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        let base = (reg as usize) * 8;
        self.entry_regs[base] = AbsByte::PubExpr { node, byte_idx: 0 };
        for k in 1..8usize {
            self.entry_regs[base + k] = AbsByte::Secret;
        }
    }

    pub fn set_entry_stack_arg_node(&mut self, stack_arg_off: u32, node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        let aw = abs_word_from_node(node);
        for k in 0..8usize {
            self.entry_overrides.push(TrackedMemByte {
                region_idx: 2,
                off: stack_arg_off + (k as u32),
                val: aw.bytes[k],
            });
        }
    }

    pub fn set_entry_stack_arg_u32_node(&mut self, stack_arg_off: u32, node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        for k in 0..4u8 {
            self.entry_overrides.push(TrackedMemByte {
                region_idx: 2,
                off: stack_arg_off + (k as u32),
                val: AbsByte::PubExpr { node, byte_idx: k },
            });
        }
    }

    pub fn set_entry_stack_arg_u16_node(&mut self, stack_arg_off: u32, node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        for k in 0..2u8 {
            self.entry_overrides.push(TrackedMemByte {
                region_idx: 2,
                off: stack_arg_off + (k as u32),
                val: AbsByte::PubExpr { node, byte_idx: k },
            });
        }
    }

    pub fn set_entry_stack_arg_u8_node(&mut self, stack_arg_off: u32, node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        self.entry_overrides.push(TrackedMemByte {
            region_idx: 2,
            off: stack_arg_off,
            val: AbsByte::PubExpr { node, byte_idx: 0 },
        });
    }

    pub fn set_entry_override_const_u64(&mut self, region_idx: u8, off: u32, val: u64) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        for k in 0..8u8 {
            self.entry_overrides.push(TrackedMemByte {
                region_idx,
                off: off + (k as u32),
                val: AbsByte::Const(((val >> (8 * (k as usize))) & 0xff) as u8),
            });
        }
    }

    pub fn set_entry_override_u64_node(&mut self, region_idx: u8, off: u32, node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        for k in 0..8u8 {
            self.entry_overrides.push(TrackedMemByte {
                region_idx,
                off: off + (k as u32),
                val: AbsByte::PubExpr { node, byte_idx: k },
            });
        }
    }

    pub fn set_entry_override_u16_node(&mut self, region_idx: u8, off: u32, node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        for k in 0..2u8 {
            self.entry_overrides.push(TrackedMemByte {
                region_idx,
                off: off + (k as u32),
                val: AbsByte::PubExpr { node, byte_idx: k },
            });
        }
    }

    /// Preserve all 8 Win64 non-volatile GPRs (`RBX, RBP, RSI, RDI, R12..R15`) across the call
    /// as fresh public scalar variables (`PubExpr(v_cs)`). Using uniform `PubExpr(v_cs)` across
    /// every M2 module boundary ensures callers that do not push a non-volatile register can still
    /// forward it cleanly into callees that push it onto M2's `PubUnknown` stack!
    pub fn preserve_nonvolatile_regs_for_code(&mut self, _code_base: u64, _code: &[u8]) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        for &reg in &WIN64_NONVOLATILE_REGS {
            let base = (reg as usize) * 8;
            // Skip if caller explicitly configured this register as an argument.
            if (0..8).any(|k| !matches!(self.entry_regs[base + k], AbsByte::Secret)) {
                continue;
            }
            let vn = self.alloc_scalar_var();
            let aw = abs_word_from_node(vn);
            write_reg_local(&mut self.entry_regs, reg, Width::W64, true, aw);
            write_reg_local(&mut self.exit_regs, reg, Width::W64, true, aw);
        }
    }

    /// Preserve Win64 non-volatile GPRs across the call, using `AbsByte::Param(slot)` for
    /// registers NOT in `pushed_mask` (untouched by the callee, so internal-helper callers can
    /// pass through `Param` NV registers without projecting them to `Secret`!) and `PubExpr(v_cs)`
    /// for registers in `pushed_mask` (spilled onto M2's `PubUnknown` stack).
    pub fn preserve_nonvolatile_regs_smart(&mut self, pushed_mask: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        for &reg in &WIN64_NONVOLATILE_REGS {
            let base = (reg as usize) * 8;
            if (0..8).any(|k| !matches!(self.entry_regs[base + k], AbsByte::Secret)) {
                continue;
            }
            if (pushed_mask & (1u16 << reg)) == 0 {
                for k in 0..8usize {
                    let slot = (base + k) as u8;
                    self.entry_regs[base + k] = AbsByte::Param(slot);
                    self.exit_regs[base + k] = AbsByte::Param(slot);
                }
            } else {
                let vn = self.alloc_scalar_var();
                let aw = abs_word_from_node(vn);
                write_reg_local(&mut self.entry_regs, reg, Width::W64, true, aw);
                write_reg_local(&mut self.exit_regs, reg, Width::W64, true, aw);
            }
        }
    }

    /// Preserve all 8 Win64 non-volatile GPRs as `AbsByte::Param(slot)` (exact bit-for-bit
    /// pass-through accepting `PubExpr`, `Const`, `Param`, or `Secret` in the caller) for leaf
    /// contracts that never touch or spill any non-volatile register (e.g. `aead::zeroize_32`).
    pub fn preserve_nonvolatile_regs_as_param(&mut self) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        for &reg in &WIN64_NONVOLATILE_REGS {
            let base = (reg as usize) * 8;
            if (0..8).any(|k| !matches!(self.entry_regs[base + k], AbsByte::Secret)) {
                continue;
            }
            for k in 0..8usize {
                let slot = (base + k) as u8;
                self.entry_regs[base + k] = AbsByte::Param(slot);
                self.exit_regs[base + k] = AbsByte::Param(slot);
            }
        }
    }

    /// Freeze entry DAG & prove `check_func_regions_valid` + `PtrInRegion` bounds so
    /// `entry_func_node_len` matches `certify_function_inner` bit-for-bit!
    pub fn freeze_entry(&mut self, rdata_base: u64, rdata: &[u8]) -> Result<(), String> {
        if self.entry_frozen.is_some() {
            return Ok(());
        }
        let mut pre_ctx = ProofCtx::new(self.preconditions.clone());
        pre_ctx.import_premises_and_saturate(&mut self.dag);
        prove_all_func_regions_valid(
            &mut self.dag,
            &mut pre_ctx,
            &self.regions,
            rdata_base,
            rdata,
        )
        .map_err(|e| format!("contract `{}` @ {:#x}: {e}", self.name, self.entry_rip))?;
        for inv in &mut self.region_invs {
            if let RegionValInvKind::PtrInRegion {
                target_region,
                min_rem_len,
                ref mut min_rem_const_node,
                ref mut target_len_bound_step,
            } = inv.kind
            {
                let mc = self.dag.const_u64(min_rem_len);
                *min_rem_const_node = mc;
                let tlen = self.regions[target_region as usize].len_node;
                let st = pre_ctx.prove_ule(&mut self.dag, mc, tlen).ok_or_else(|| {
                    format!(
                        "contract `{}`: PtrInRegion target len bound failed",
                        self.name
                    )
                })?;
                *target_len_bound_step = st;
            }
        }
        // Explicitly emit `Premise` steps for M2 stack lower/upper `Ule` bounds so
        // frozen `uws_x86_ct::symbolic::safety_cfi::check_m2_func_stack_ok` finds them in `precond_steps`!
        for (pi, c) in self.preconditions.iter().enumerate() {
            if let Constraint::Ule { a, b } = *c {
                if a == self.sb_node || b == self.sb_node {
                    if !pre_ctx.steps.iter().any(|st| st.out == *c) {
                        pre_ctx.steps.push(VerifiedStep {
                            rule: ProofRule::Premise { idx: pi as u16 },
                            out: *c,
                        });
                    }
                }
            }
        }
        let num_func_vars = self.dag.num_vars;
        let efn = self.dag.nodes.len() as u16;
        self.entry_frozen = Some((num_func_vars, efn, pre_ctx.steps));
        Ok(())
    }

    /// Allocate an existential exit variable (only after `freeze_entry`).
    pub fn alloc_exit_var(&mut self) -> u16 {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        let v = self.dag.alloc_var();
        let idx = self.dag.nodes.len() as u16;
        self.dag.nodes.push(SymNode::Var(v));
        idx
    }

    /// Intern a constant into the post-entry section of `func_nodes` (after `freeze_entry`).
    pub fn exit_const_u64(&mut self, c: u64) -> u16 {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        if let Some(pos) = self
            .dag
            .nodes
            .iter()
            .position(|n| matches!(*n, SymNode::Const(v) if v == c))
        {
            pos as u16
        } else {
            let idx = self.dag.nodes.len() as u16;
            self.dag.nodes.push(SymNode::Const(c));
            idx
        }
    }

    pub fn set_exit_reg_node(&mut self, reg: u8, node: u16) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        write_reg_local(
            &mut self.exit_regs,
            reg,
            Width::W64,
            true,
            abs_word_from_node(node),
        );
    }

    pub fn set_exit_reg_const(&mut self, reg: u8, val: u64) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        write_reg_local(
            &mut self.exit_regs,
            reg,
            Width::W64,
            true,
            abs_word_const(val),
        );
    }

    pub fn set_exit_reg_u8_node(&mut self, reg: u8, node: u16) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        let base = (reg as usize) * 8;
        self.exit_regs[base] = AbsByte::PubExpr { node, byte_idx: 0 };
        for k in 1..8usize {
            self.exit_regs[base + k] = AbsByte::Secret;
        }
    }

    pub fn set_exit_reg_u32_node(&mut self, reg: u8, node: u16) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        let base = (reg as usize) * 8;
        for k in 0..4usize {
            self.exit_regs[base + k] = AbsByte::PubExpr {
                node,
                byte_idx: k as u8,
            };
        }
        for k in 4..8usize {
            self.exit_regs[base + k] = AbsByte::Secret;
        }
    }

    pub fn add_postcond(&mut self, c: Constraint) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        if !self.postconditions.contains(&c) {
            self.postconditions.push(c);
        }
    }

    pub fn set_exit_override_const_u64(&mut self, region_idx: u8, off: u32, val: u64) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        for k in 0..8u8 {
            self.exit_overrides.push(TrackedMemByte {
                region_idx,
                off: off + (k as u32),
                val: AbsByte::Const(((val >> (8 * (k as usize))) & 0xff) as u8),
            });
        }
    }

    pub fn set_exit_override_u64_node(&mut self, region_idx: u8, off: u32, node: u16) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        for k in 0..8u8 {
            self.exit_overrides.push(TrackedMemByte {
                region_idx,
                off: off + (k as u32),
                val: AbsByte::PubExpr { node, byte_idx: k },
            });
        }
    }

    /// Configure an sret `Option<(u8, usize)>` 2-exit return spec written to `sret_ridx`:
    /// - Primary (`Some((ctype, clen))`): `sret[0..8] = Const(1)`, `sret[0x10..0x18] = ev_len`,
    ///   with postconditions `ev_len <= max_len_node` (and `ev_len <= const_max_len` if provided).
    /// - Alternate (`None`): `sret[0..8] = Const(0)`, preserving non-volatile regs & `RSP + 8`.
    pub fn set_sret_option_u8_usize_return(
        &mut self,
        sret_ridx: u8,
        max_len_node: u16,
        const_max_len: Option<u64>,
    ) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        let ev_len = self.alloc_exit_var();
        self.set_exit_override_const_u64(sret_ridx, 0, 1);
        self.set_exit_override_u64_node(sret_ridx, 0x10, ev_len);
        self.add_postcond(Constraint::Ule {
            a: ev_len,
            b: max_len_node,
        });
        if let Some(c_max) = const_max_len {
            let c_node = self.exit_const_u64(c_max);
            self.add_postcond(Constraint::Ule {
                a: ev_len,
                b: c_node,
            });
        }
        let mut alt_ovs = Vec::with_capacity(8);
        for k in 0..8u8 {
            alt_ovs.push(TrackedMemByte {
                region_idx: sret_ridx,
                off: k as u32,
                val: AbsByte::Const(0),
            });
        }
        self.alt_exit = Some(OwnedAltExitSpec {
            postconditions: Vec::new(),
            exit_core: SymCoreState {
                regs: self.exit_regs,
                flags: self.exit_flags,
                rip: 0,
            },
            exit_overrides: alt_ovs,
        });
    }

    /// Configure a 2-exit sret `Option<T>` return where the `None` path (`alt_exit`)
    /// writes `none_val` (little-endian, `disc_len` bytes) at `sret[disc_off..disc_off+disc_len]`.
    pub fn set_sret_option_none_exit(
        &mut self,
        sret_ridx: u8,
        disc_off: u32,
        disc_len: u8,
        none_val: u64,
    ) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        let mut alt_ovs = Vec::with_capacity(disc_len as usize);
        for k in 0..disc_len {
            alt_ovs.push(TrackedMemByte {
                region_idx: sret_ridx,
                off: disc_off + (k as u32),
                val: AbsByte::Const(((none_val >> (8 * (k as usize))) & 0xff) as u8),
            });
        }
        self.alt_exit = Some(OwnedAltExitSpec {
            postconditions: Vec::new(),
            exit_core: SymCoreState {
                regs: self.exit_regs,
                flags: self.exit_flags,
                rip: 0,
            },
            exit_overrides: alt_ovs,
        });
    }

    /// Configure an `Option<usize>` 2-exit return spec in `(RAX, RDX)`:
    /// - Primary (`Some(n)`): `RAX = 1` (or symbolic `0 <= tag <= 1` when `sym_tag == true`),
    ///   `RDX = ev_val`, `postconditions: ev_val <= max_val` (and `min_val <= ev_val` if `min_val > 0`).
    /// - Alternate (`None`): `RAX = 0`, `RDX = Secret`, preserving non-volatile regs & `RSP + 8`.
    pub fn set_option_usize_return(&mut self, min_val: u64, max_val: u64, sym_tag: bool) -> u16 {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        let alt_regs = {
            let mut r = self.exit_regs;
            write_reg_local(&mut r, REG_RAX, Width::W64, true, abs_word_const(0));
            for k in 0..8usize {
                r[(REG_RDX as usize) * 8 + k] = AbsByte::Secret;
            }
            r
        };
        let ev_val = self.alloc_exit_var();
        if sym_tag {
            let ev_tag = self.alloc_exit_var();
            let c1 = self.exit_const_u64(1);
            self.set_exit_reg_node(REG_RAX, ev_tag);
            self.add_postcond(Constraint::Ule { a: ev_tag, b: c1 });
        } else {
            self.set_exit_reg_const(REG_RAX, 1);
        }
        self.set_exit_reg_node(REG_RDX, ev_val);
        if max_val < u64::MAX {
            let c_max = self.exit_const_u64(max_val);
            self.add_postcond(Constraint::Ule {
                a: ev_val,
                b: c_max,
            });
        }
        if min_val > 0 {
            let c_min = self.exit_const_u64(min_val);
            self.add_postcond(Constraint::Ule {
                a: c_min,
                b: ev_val,
            });
        }
        self.alt_exit = Some(OwnedAltExitSpec {
            postconditions: Vec::new(),
            exit_core: SymCoreState {
                regs: alt_regs,
                flags: self.exit_flags,
                rip: 0,
            },
            exit_overrides: Vec::new(),
        });
        ev_val
    }

    /// Configure a packed `Option<[u8; 4]>` 2-exit return spec in `RAX`:
    /// - Primary (`Some(ip)`): 8 B public `ev_ret` in `RAX`.
    /// - Alternate (`None`): `AL = Const(0)`, bytes `1..8` of `RAX = Secret`.
    pub fn set_option_ipv4_packed_return(&mut self) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        let alt_regs = {
            let mut r = self.exit_regs;
            r[(REG_RAX as usize) * 8] = AbsByte::Const(0);
            for k in 1..8usize {
                r[(REG_RAX as usize) * 8 + k] = AbsByte::Secret;
            }
            r
        };
        let ev_ret = self.alloc_exit_var();
        self.set_exit_reg_node(REG_RAX, ev_ret);
        self.alt_exit = Some(OwnedAltExitSpec {
            postconditions: Vec::new(),
            exit_core: SymCoreState {
                regs: alt_regs,
                flags: self.exit_flags,
                rip: 0,
            },
            exit_overrides: Vec::new(),
        });
    }

    /// Configure a `bool` 2-exit return spec in `AL`:
    /// - Primary (`true`): `AL = Const(1)`, bytes `1..8` of `RAX = Secret`.
    /// - Alternate (`false`): `AL = Const(0)`, bytes `1..8` of `RAX = Secret`.
    pub fn set_bool_split_return(&mut self) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        self.exit_regs[(REG_RAX as usize) * 8] = AbsByte::Const(1);
        for k in 1..8usize {
            self.exit_regs[(REG_RAX as usize) * 8 + k] = AbsByte::Secret;
        }
        let alt_regs = {
            let mut r = self.exit_regs;
            r[(REG_RAX as usize) * 8] = AbsByte::Const(0);
            for k in 1..8usize {
                r[(REG_RAX as usize) * 8 + k] = AbsByte::Secret;
            }
            r
        };
        self.alt_exit = Some(OwnedAltExitSpec {
            postconditions: Vec::new(),
            exit_core: SymCoreState {
                regs: alt_regs,
                flags: self.exit_flags,
                rip: 0,
            },
            exit_overrides: Vec::new(),
        });
    }

    #[allow(dead_code)]
    pub fn region_len_node(&self, ridx: u8) -> u16 {
        self.regions[ridx as usize].len_node
    }

    #[allow(dead_code)]
    pub fn add_entry_pub_range(&mut self, region_idx: u8, off_node: u16, len_node: u16) {
        assert!(self.entry_frozen.is_none(), "entry spec already frozen");
        self.entry_pub_ranges.push(PubMemRange {
            region_idx,
            off_node,
            len_node,
        });
    }

    pub fn add_exit_pub_range(&mut self, region_idx: u8, off_node: u16, len_node: u16) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        self.exit_pub_ranges.push(PubMemRange {
            region_idx,
            off_node,
            len_node,
        });
    }

    #[allow(dead_code)]
    pub fn add_alt_exit_pub_range(&mut self, region_idx: u8, off_node: u16, len_node: u16) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        self.alt_exit_pub_ranges.push(PubMemRange {
            region_idx,
            off_node,
            len_node,
        });
    }

    pub fn add_alt_exit_untouched_region(&mut self, region_idx: u8) {
        assert!(self.entry_frozen.is_some(), "call freeze_entry first");
        if region_idx < 64 {
            self.alt_exit_untouched_regions |= 1u64 << region_idx;
        }
    }

    pub fn build(mut self, rdata_base: u64, rdata: &[u8]) -> Result<DeclaredFnSpec, String> {
        if self.entry_frozen.is_none() {
            self.freeze_entry(rdata_base, rdata)?;
        }
        let (num_func_vars, entry_func_node_len, precond_steps) =
            self.entry_frozen.expect("frozen");
        let num_exit_vars = self.dag.num_vars;
        let _ = self.stack_top;
        let _ = self.rsp_entry_node;
        let _ = self.rsp_exit_node;
        Ok(DeclaredFnSpec {
            name: self.name,
            entry_rip: self.entry_rip,
            expected_irq_rip: self.expected_irq_rip,
            isr_frame_region: None,
            max_stack_bytes: self.max_stack_bytes,
            num_func_vars,
            num_exit_vars,
            entry_func_node_len,
            ret_addr_node: self.ret_addr_node,
            func_nodes: self.dag.nodes,
            preconditions: self.preconditions,
            precond_steps,
            postconditions: self.postconditions,
            regions: self.regions,
            region_invs: self.region_invs,
            entry_core: SymCoreState {
                regs: self.entry_regs,
                flags: self.entry_flags,
                rip: self.entry_rip,
            },
            entry_overrides: self.entry_overrides,
            exit_core: SymCoreState {
                regs: self.exit_regs,
                flags: self.exit_flags,
                rip: 0,
            },
            exit_overrides: self.exit_overrides,
            alt_exit: self.alt_exit,
            entry_pub_ranges: self.entry_pub_ranges,
            exit_pub_ranges: self.exit_pub_ranges,
            alt_exit_pub_ranges: self.alt_exit_pub_ranges,
            alt_exit_untouched_regions: self.alt_exit_untouched_regions,
        })
    }
}
