//! Single-block symbolic instruction stepping loop (`BundleBuilder::explore_block_body`).

use super::*;

impl<'a> BundleBuilder<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn explore_block_body(
        &mut self,
        fn_name: &str,
        num_func_vars: u16,
        ret_addr_node: u16,
        func_nodes: &[SymNode],
        regions: &[MemRegionSpec],
        b_idx: usize,
        mut dag: SymDag,
        mut assumptions: Vec<Constraint>,
        mut ctx: ProofCtx,
        mut core: SymCoreState,
        entry_overrides: Vec<TrackedMemByte>,
        loop_scope: Option<u16>,
        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
        slots: &mut Vec<BlockSlot>,
        ret_sites: &mut Vec<RetSite>,
    ) -> Result<(), String> {
        let mut ov_buf = alloc_override_buf();
        if entry_overrides.len() > MAX_OVERRIDES {
            return Err(format!("{fn_name}: entry_overrides > MAX_OVERRIDES"));
        }
        let mut ov_len = entry_overrides.len();
        ov_buf[..ov_len].copy_from_slice(&entry_overrides);

        let num_entry_vars = slots[b_idx].num_vars;
        let max_dfs_depth = if self.m2.is_some() { 8192 } else { 256 };
        if ancestors.len() > max_dfs_depth {
            let tail: Vec<(Option<u16>, String)> = ancestors
                .iter()
                .rev()
                .take(16)
                .map(|(sc, r, _)| (*sc, format!("0x{r:x}")))
                .collect();
            return Err(format!(
                "{fn_name}: explore_block_dfs depth > {max_dfs_depth} (b_idx={b_idx}, rip=0x{:x}, scope={loop_scope:?}, tail={tail:?})",
                core.rip
            ));
        }
        let num_entry_assumptions = assumptions.len() as u16;
        let mut block_fresh_vars: Vec<FreshVarDecl> = Vec::new();
        let mut cur_var = num_entry_vars;
        let mut inst_hints: Vec<InstCertHint> = Vec::new();
        let mut cur_prs: Vec<PubMemRange> = slots[b_idx].entry_pub_ranges.clone();
        let mut m3_inst_certs: Vec<OwnedInstReleaseCert> = Vec::new();
        let mut block_flag_consts: Vec<u64> = self.last_flag_consts.clone();
        let (pre_call_promote_vcs, pre_call_dead_vcs) = self.pre_call_cached_vcs_masks(core.rip);

        #[derive(Clone, Debug)]
        enum SecretOrigin {
            EntryReg(u8),
            EntryFlags,
            LoadedMem {
                rip: u64,
                region_idx: u8,
                const_off: Option<u32>,
            },
            Derived {
                rip: u64,
                from: Box<SecretOrigin>,
            },
        }
        fn fmt_origin(o: &SecretOrigin, depth: u8) -> String {
            match o {
                SecretOrigin::EntryReg(r) => format!("entry reg[{r}]"),
                SecretOrigin::EntryFlags => "entry flags".to_string(),
                SecretOrigin::LoadedMem {
                    rip,
                    region_idx,
                    const_off,
                } => format!("loaded from region[{region_idx}] off {const_off:?} at {rip:#x}"),
                SecretOrigin::Derived { rip, from } => {
                    if depth >= 3 {
                        format!("derived at {rip:#x} (..)")
                    } else {
                        format!("derived at {rip:#x} <- {}", fmt_origin(from, depth + 1))
                    }
                }
            }
        }
        let mut reg_origins: [Option<SecretOrigin>; 16] = core::array::from_fn(|r| {
            core.regs[r * 8..(r + 1) * 8]
                .iter()
                .any(|b| matches!(b, AbsByte::Secret))
                .then_some(SecretOrigin::EntryReg(r as u8))
        });
        let mut flag_origin: Option<SecretOrigin> = [
            core.flags.cf,
            core.flags.pf,
            core.flags.af,
            core.flags.zf,
            core.flags.sf,
            core.flags.of,
        ]
        .iter()
        .any(|f| matches!(f, AbsFlag::Secret))
        .then_some(SecretOrigin::EntryFlags);

        let mut ymm_state: Option<Box<uws_x86_ct::symbolic::simd::SymYmmState>> =
            slots[b_idx].entry_ymm.clone();
        loop {
            let (inst, inst_len) = decode_at_rip(self.code_base, self.code, core.rip)
                .map_err(|e| format!("{fn_name}: {e}"))?;
            self.record_goal_and_check_budget(
                fn_name,
                core.rip,
                slots.len(),
                format!(
                    "step {inst:?} at 0x{:x} in {fn_name} (block {b_idx})",
                    core.rip
                ),
            )?;
            let mut cur_releases: Vec<ReleaseWitness> = if let Some(ref m3) = self.m3 {
                secrecy_releases::apply_releases_at_rip(
                    fn_name,
                    m3,
                    regions,
                    self.rdata_base,
                    self.rdata,
                    &mut dag,
                    &mut ctx,
                    &mut block_fresh_vars,
                    &mut cur_var,
                    &mut core,
                    &ov_buf[..ov_len],
                    &mut cur_prs,
                )?
            } else {
                Vec::new()
            };

            let is_term = matches!(
                inst,
                X86Inst::Jmp { .. }
                    | X86Inst::Jcc { .. }
                    | X86Inst::Ret
                    | X86Inst::Iretq
                    | X86Inst::Hlt
                    | X86Inst::Ud2
                    | X86Inst::RepMovs { .. }
                    | X86Inst::RepStos { .. }
                    | X86Inst::Call { .. }
            );
            if !is_term {
                match inst {
                    X86Inst::AluBin {
                        bin_op: AluOp::Cmp | AluOp::Sub | AluOp::Add,
                        width,
                        dst,
                        src_op,
                        has_rex,
                    } => {
                        block_flag_consts.clear();
                        let wmask = match width {
                            Width::W8 => 0xffu64,
                            Width::W16 => 0xffffu64,
                            Width::W32 => 0xffff_ffffu64,
                            Width::W64 => u64::MAX,
                        };
                        if let Operand::Imm(imm) = src_op {
                            block_flag_consts.push(imm & wmask);
                        } else {
                            if let Operand::Reg(r) = src_op {
                                let aw = read_reg_local(&core.regs, r, width, has_rex);
                                if let Some(h) = ctx.prove_word_pub_masked(&mut dag, &aw, width) {
                                    if let Some(gv) = dag.eval_ground_u64(h.node) {
                                        block_flag_consts.push(gv & wmask);
                                    }
                                }
                            }
                            if let RegOrMem::Reg(r) = dst {
                                let aw = read_reg_local(&core.regs, r, width, has_rex);
                                if let Some(h) = ctx.prove_word_pub_masked(&mut dag, &aw, width) {
                                    if let Some(gv) = dag.eval_ground_u64(h.node) {
                                        if !block_flag_consts.contains(&(gv & wmask)) {
                                            block_flag_consts.push(gv & wmask);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    X86Inst::AluBin { .. }
                    | X86Inst::AluUnary {
                        un_op: UnaryOp::Inc | UnaryOp::Dec | UnaryOp::Neg,
                        ..
                    }
                    | X86Inst::BitTest { .. }
                    | X86Inst::Mul { .. }
                    | X86Inst::Cpuid
                    | X86Inst::Rdrand { .. }
                    | X86Inst::Rdseed { .. }
                    | X86Inst::Xadd { .. }
                    | X86Inst::Cmpxchg { .. } => {
                        block_flag_consts.clear();
                    }
                    _ => {}
                }
                let in_simd_leaf =
                    ymm_state.is_some() || slots.iter().any(|s| s.entry_ymm.is_some());
                let single_trace_pub_rng = self.m3.is_none()
                    && !in_simd_leaf
                    && self.m2.as_ref().is_some_and(|m| m.single_trace_pub_rng);
                let pre_regs = core.regs;
                let pre_inst_cur_var = cur_var;
                let pre_prs = if self.m3.is_some() {
                    cur_prs.clone()
                } else {
                    Vec::new()
                };
                // Single-trace M2 pre-step promotion: when an instruction requires a public
                // status flag (e.g. `adc`/`sbb` after `cmp` on a `Secret` stack/buffer byte,
                // or `setcc`/`cmovcc` on a `Secret` flag) or a public register operand (e.g.
                // a `Secret` register used in a memory address, shift count, or `cmp`/`test`
                // with `Const(0)` upper bytes), promote that one flag/register slice to a fresh
                // public `Var(fv)` right before `step_sym_inst`!
                let mut st_promote: Option<SingleTracePromote> = None;
                if single_trace_pub_rng {
                    let stack_is_pub_unk =
                        matches!(regions[0].default_class, RegionDefault::PubUnknown);
                    let reg_has_secret = |r: u8, w: Width| -> bool {
                        let base = (r as usize) * 8;
                        (0..w.byte_len()).any(|k| matches!(core.regs[base + k], AbsByte::Secret))
                    };
                    let mem_store_secret_reg =
                        |r: u8, w: Width, has_rex: bool| -> Option<(u8, Width)> {
                            if matches!(w, Width::W8) && !has_rex && (4..=7).contains(&r) {
                                matches!(core.regs[((r - 4) as usize) * 8 + 1], AbsByte::Secret)
                                    .then_some((r - 4, Width::W16))
                            } else if reg_has_secret(r, w) {
                                Some((r, w))
                            } else {
                                None
                            }
                        };
                    // Detect a zero-extended u8/u16 secret value (e.g. `movzbl`/`movzwl` from a
                    // `Secret` `StackFrame` packet buffer): bytes `0..sw` contain `Secret` and
                    // all higher bytes `sw..8` are `Const(0)` (never touches `Param` or 32/64-bit
                    // crypto words like SHA-256).
                    let reg_zext_small_secret = |r: u8| -> Option<Width> {
                        let base = (r as usize) * 8;
                        if (0..8).any(|k| matches!(core.regs[base + k], AbsByte::Param(_))) {
                            return None;
                        }
                        if matches!(core.regs[base], AbsByte::Secret)
                            && (1..8).all(|k| core.regs[base + k] == AbsByte::Const(0))
                        {
                            return Some(Width::W8);
                        }
                        if (0..2).any(|k| matches!(core.regs[base + k], AbsByte::Secret))
                            && (2..8).all(|k| core.regs[base + k] == AbsByte::Const(0))
                        {
                            return Some(Width::W16);
                        }
                        None
                    };
                    let mut chosen: Option<SingleTracePromote> = match inst {
                        X86Inst::AluBin {
                            bin_op: AluOp::Adc | AluOp::Sbb,
                            ..
                        } if matches!(core.flags.cf, AbsFlag::Secret) => {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Flag {
                                which: FlagId::Cf,
                                var_node: vn,
                            })
                        }
                        X86Inst::Push {
                            src_op: Operand::Reg(r),
                        } if stack_is_pub_unk && reg_has_secret(r, Width::W64) => {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: r,
                                width: Width::W64,
                                var_node: vn,
                            })
                        }
                        X86Inst::Mov {
                            width,
                            has_rex,
                            dst: RegOrMem::Mem(_),
                            src_op: Operand::Reg(r),
                        } if fn_name.contains("ct_release_")
                            && !(matches!(width, Width::W8)
                                && !has_rex
                                && (4..=7).contains(&r))
                            && (0..width.byte_len()).any(|k| {
                                matches!(
                                    core.regs[(r as usize) * 8 + k],
                                    AbsByte::Secret | AbsByte::Param(_)
                                )
                            }) =>
                        {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: r,
                                width,
                                var_node: vn,
                            })
                        }
                        X86Inst::Mov {
                            width,
                            has_rex,
                            dst: RegOrMem::Mem(addr),
                            src_op: Operand::Reg(r),
                        } if (stack_is_pub_unk || addr.rip_rel || addr.base != Some(REG_RSP))
                            && mem_store_secret_reg(r, width, has_rex).is_some() =>
                        {
                            let (pr, pw) = mem_store_secret_reg(r, width, has_rex).unwrap();
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: pr,
                                width: pw,
                                var_node: vn,
                            })
                        }
                        X86Inst::Shift {
                            count: ShiftCount::Cl,
                            ..
                        }
                        | X86Inst::DoubleShift {
                            count: ShiftCount::Cl,
                            ..
                        } if reg_has_secret(REG_RCX, Width::W8) => {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: REG_RCX,
                                width: Width::W8,
                                var_node: vn,
                            })
                        }
                        X86Inst::Div {
                            width,
                            src: RegOrMem::Reg(r),
                            ..
                        } if reg_has_secret(r, width) => {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: r,
                                width,
                                var_node: vn,
                            })
                        }
                        X86Inst::PortOut { width, .. } if reg_has_secret(REG_RAX, width) => {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: REG_RAX,
                                width,
                                var_node: vn,
                            })
                        }
                        // LLVM `Option<[u8; 4]>` return packing (`shl r, 8; movzx eax, al; or rax, r`)
                        // leaves payload reg `r` undef (`Secret`) on the `None` path; promoting `r`
                        // in M2 single-trace mode keeps the packed 64-bit `RAX` return value public.
                        X86Inst::AluBin {
                            bin_op: AluOp::Or,
                            width: Width::W64,
                            dst: RegOrMem::Reg(REG_RAX),
                            src_op: Operand::Reg(r),
                            ..
                        } if self.m2_contracts.is_some()
                            && !reg_has_secret(REG_RAX, Width::W64)
                            && reg_has_secret(r, Width::W64) =>
                        {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: r,
                                width: Width::W64,
                                var_node: vn,
                            })
                        }
                        // LLVM `setcc r8; mov r32_saved, r32` (e.g. `try_plan_buffered_http`
                        // `setne al; je; mov ebp, eax`): `r` is completely dead (`Secret`) before
                        // `setcc`, so promoting `r32` before `setcc` keeps bytes 1..3 public while
                        // `setcc` overwrites byte 0 with exact `SetccVal <= 1`, enabling normal
                        // callee-saved preservation of `r32_saved` across subsequent calls.
                        X86Inst::Setcc {
                            dst: RegOrMem::Reg(r),
                            has_rex,
                            ..
                        } if self.m2_contracts.is_some()
                            && !(!has_rex && (4..=7).contains(&r))
                            && (1..4).any(|k| {
                                matches!(core.regs[(r as usize) * 8 + k], AbsByte::Secret)
                            }) =>
                        {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: r,
                                width: Width::W32,
                                var_node: vn,
                            })
                        }
                        X86Inst::AluBin {
                            bin_op: AluOp::Cmp,
                            width,
                            dst: RegOrMem::Reg(r1),
                            src_op: Operand::Reg(r2),
                            ..
                        } if matches!(width, Width::W64 | Width::W32)
                            && (reg_has_secret(r1, width) ^ reg_has_secret(r2, width))
                            && reg_zext_small_secret(if reg_has_secret(r1, width) {
                                r1
                            } else {
                                r2
                            })
                            .is_none() =>
                        {
                            let r = if reg_has_secret(r1, width) { r1 } else { r2 };
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: r,
                                width,
                                var_node: vn,
                            })
                        }
                        X86Inst::AluBin {
                            bin_op: AluOp::Cmp,
                            width,
                            dst: RegOrMem::Reg(r),
                            src_op: Operand::Imm(_) | Operand::Mem(_),
                            ..
                        } if matches!(width, Width::W64 | Width::W32)
                            && reg_has_secret(r, width)
                            && reg_zext_small_secret(r).is_none() =>
                        {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: r,
                                width,
                                var_node: vn,
                            })
                        }
                        X86Inst::AluBin {
                            bin_op: AluOp::Cmp,
                            width,
                            dst: RegOrMem::Mem(_),
                            src_op: Operand::Reg(r),
                            ..
                        } if matches!(width, Width::W64 | Width::W32)
                            && reg_has_secret(r, width)
                            && reg_zext_small_secret(r).is_none() =>
                        {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: r,
                                width,
                                var_node: vn,
                            })
                        }
                        X86Inst::AluBin {
                            bin_op: AluOp::Test,
                            width,
                            dst: RegOrMem::Reg(r1),
                            src_op: Operand::Reg(r2),
                            ..
                        } if r1 == r2
                            && matches!(width, Width::W64 | Width::W32)
                            && reg_has_secret(r1, width)
                            && reg_zext_small_secret(r1).is_none()
                            && decode_at_rip(
                                self.code_base,
                                self.code,
                                core.rip.wrapping_add(inst_len as u64),
                            )
                            .ok()
                            .is_some_and(|(next_inst, _)| {
                                matches!(next_inst, X86Inst::Setcc { .. })
                            }) =>
                        {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: r1,
                                width,
                                var_node: vn,
                            })
                        }
                        X86Inst::AluBin {
                            bin_op,
                            width,
                            has_rex,
                            dst: RegOrMem::Mem(_),
                            src_op: Operand::Reg(r),
                        } if stack_is_pub_unk
                            && !matches!(bin_op, AluOp::Cmp | AluOp::Test)
                            && mem_store_secret_reg(r, width, has_rex).is_some() =>
                        {
                            let (pr, pw) = mem_store_secret_reg(r, width, has_rex).unwrap();
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: pr,
                                width: pw,
                                var_node: vn,
                            })
                        }
                        X86Inst::AluBin {
                            bin_op: AluOp::And,
                            width,
                            dst: RegOrMem::Reg(r),
                            src_op: Operand::Imm(imm),
                            ..
                        } if matches!(width, Width::W64 | Width::W32)
                            && imm > 0
                            && imm <= 0xffff
                            && reg_has_secret(r, width)
                            && !(0..width.byte_len()).any(|k| {
                                matches!(core.regs[(r as usize) * 8 + k], AbsByte::Param(_))
                            })
                            && reg_zext_small_secret(r).is_none()
                            && decode_at_rip(
                                self.code_base,
                                self.code,
                                core.rip.wrapping_add(inst_len as u64),
                            )
                            .ok()
                            .is_some_and(|(next_inst, _)| {
                                match next_inst {
                                    X86Inst::Mul {
                                        form:
                                            uws_x86_ct::isa::model::MulForm::TwoOp { dst_reg, src }
                                            | uws_x86_ct::isa::model::MulForm::ThreeOp {
                                                dst_reg,
                                                src,
                                                ..
                                            },
                                        ..
                                    } => dst_reg == r || src == RegOrMem::Reg(r),
                                    X86Inst::Lea { addr, .. } => {
                                        addr.base == Some(r)
                                            || addr.index.is_some_and(|(ix, _)| ix == r)
                                    }
                                    X86Inst::Shift {
                                        dst: RegOrMem::Reg(dr),
                                        ..
                                    } => dr == r,
                                    X86Inst::AluBin {
                                        bin_op: AluOp::Cmp | AluOp::Test | AluOp::Add | AluOp::Sub,
                                        dst,
                                        src_op,
                                        ..
                                    } => dst == RegOrMem::Reg(r) || src_op == Operand::Reg(r),
                                    _ => false,
                                }
                            }) =>
                        {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            Some(SingleTracePromote::Reg {
                                reg: r,
                                width,
                                var_node: vn,
                            })
                        }
                        _ => None,
                    };
                    if chosen.is_none()
                        && matches!(
                            inst,
                            X86Inst::AluBin {
                                bin_op: AluOp::Sub,
                                width: Width::W64 | Width::W32,
                                dst: RegOrMem::Reg(_),
                                src_op: Operand::Reg(_) | Operand::Imm(_),
                                ..
                            }
                        )
                    {
                        let reg_has_param = |r: u8, w: Width| -> bool {
                            let base = (r as usize) * 8;
                            (0..w.byte_len())
                                .any(|k| matches!(core.regs[base + k], AbsByte::Param(_)))
                        };
                        let followed =
                            self.flags_consumed_by_jcc(core.rip.wrapping_add(inst_len as u64));
                        if let Some((r, w)) = single_trace_sub_jcc_cand_reg(
                            inst,
                            followed,
                            reg_has_secret,
                            reg_has_param,
                            |reg| reg_zext_small_secret(reg).is_some(),
                        ) {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            chosen = Some(SingleTracePromote::Reg {
                                reg: r,
                                width: w,
                                var_node: vn,
                            });
                        }
                    }
                    if chosen.is_none() {
                        let cand_reg = single_trace_zext_cand_reg(inst, |r| {
                            reg_zext_small_secret(r).is_some()
                        });
                        if let Some(r) = cand_reg {
                            if let Some(sw) = reg_zext_small_secret(r) {
                                let fv = dag.alloc_var();
                                block_fresh_vars.push(FreshVarDecl::Unconstrained);
                                let vn = dag.var(fv);
                                chosen = Some(SingleTracePromote::Reg {
                                    reg: r,
                                    width: sw,
                                    var_node: vn,
                                });
                            }
                        }
                    }
                    if chosen.is_none() {
                        if let Some(which) =
                            single_trace_cmov_ptr_secret_flag(inst, &mut dag, &core, regions)
                        {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            chosen = Some(SingleTracePromote::Flag {
                                which,
                                var_node: vn,
                            });
                        }
                    }
                    if chosen.is_none()
                        && stack_is_pub_unk
                        && let X86Inst::Setcc {
                            cc,
                            dst: RegOrMem::Mem(_),
                            ..
                        } = inst
                    {
                        let needed: &[FlagId] = match cc {
                            0x0 | 0x1 => &[FlagId::Of],
                            0x2 | 0x3 => &[FlagId::Cf],
                            0x4 | 0x5 => &[FlagId::Zf],
                            0x6 | 0x7 => &[FlagId::Cf, FlagId::Zf],
                            0x8 | 0x9 => &[FlagId::Sf],
                            0xa | 0xb => &[FlagId::Pf],
                            0xc | 0xd => &[FlagId::Sf, FlagId::Of],
                            0xe | 0xf => &[FlagId::Zf, FlagId::Sf, FlagId::Of],
                            _ => &[],
                        };
                        let mut secret_flag: Option<FlagId> = None;
                        let mut multiple = false;
                        for &fid in needed {
                            let f = match fid {
                                FlagId::Cf => core.flags.cf,
                                FlagId::Pf => core.flags.pf,
                                FlagId::Af => core.flags.af,
                                FlagId::Zf => core.flags.zf,
                                FlagId::Sf => core.flags.sf,
                                FlagId::Of => core.flags.of,
                            };
                            if matches!(f, AbsFlag::Secret) {
                                if secret_flag.is_some() {
                                    multiple = true;
                                    break;
                                }
                                secret_flag = Some(fid);
                            }
                        }
                        if !multiple && let Some(which) = secret_flag {
                            let fv = dag.alloc_var();
                            block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            let vn = dag.var(fv);
                            chosen = Some(SingleTracePromote::Flag {
                                which,
                                var_node: vn,
                            });
                        }
                    }
                    if chosen.is_none() && pre_call_promote_vcs != 0 {
                        let overwritten_reg: Option<u8> = match inst {
                            X86Inst::Mov {
                                dst: RegOrMem::Reg(r),
                                ..
                            }
                            | X86Inst::Movzx { dst_reg: r, .. }
                            | X86Inst::Movsx { dst_reg: r, .. }
                            | X86Inst::Lea { dst_reg: r, .. }
                            | X86Inst::Pop { dst_reg: r } => Some(r),
                            _ => None,
                        };
                        for r in [3u8, 5, 6, 7, 12, 13, 14, 15] {
                            if (pre_call_promote_vcs & (1u16 << r)) == 0
                                || overwritten_reg == Some(r)
                            {
                                continue;
                            }
                            let base = (r as usize) * 8;
                            let is_pub = |b: AbsByte| {
                                matches!(b, AbsByte::Const(_) | AbsByte::PubExpr { .. })
                            };
                            let prom_w = if (0..8)
                                .all(|k| matches!(core.regs[base + k], AbsByte::Secret))
                                || ((pre_call_dead_vcs & (1u16 << r)) != 0
                                    && (0..8)
                                        .any(|k| matches!(core.regs[base + k], AbsByte::Secret))
                                    && !(0..8)
                                        .any(|k| matches!(core.regs[base + k], AbsByte::Param(_))))
                            {
                                Some(Width::W64)
                            } else if (0..4).all(|k| matches!(core.regs[base + k], AbsByte::Secret))
                                && (4..8).all(|k| is_pub(core.regs[base + k]))
                            {
                                Some(Width::W32)
                            } else if (0..2).all(|k| matches!(core.regs[base + k], AbsByte::Secret))
                                && (2..8).all(|k| is_pub(core.regs[base + k]))
                            {
                                Some(Width::W16)
                            } else if matches!(core.regs[base], AbsByte::Secret)
                                && (1..8).all(|k| is_pub(core.regs[base + k]))
                            {
                                Some(Width::W8)
                            } else {
                                None
                            };
                            if let Some(w) = prom_w {
                                let fv = dag.alloc_var();
                                block_fresh_vars.push(FreshVarDecl::Unconstrained);
                                let vn = dag.var(fv);
                                chosen = Some(SingleTracePromote::Reg {
                                    reg: r,
                                    width: w,
                                    var_node: vn,
                                });
                                break;
                            }
                        }
                    }
                    if let Some(prom) = chosen {
                        match prom {
                            SingleTracePromote::Flag { which, var_node } => match which {
                                FlagId::Cf => core.flags.cf = AbsFlag::Sym(var_node),
                                FlagId::Pf => core.flags.pf = AbsFlag::Sym(var_node),
                                FlagId::Af => core.flags.af = AbsFlag::Sym(var_node),
                                FlagId::Zf => core.flags.zf = AbsFlag::Sym(var_node),
                                FlagId::Sf => core.flags.sf = AbsFlag::Sym(var_node),
                                FlagId::Of => core.flags.of = AbsFlag::Sym(var_node),
                            },
                            SingleTracePromote::Reg {
                                reg,
                                width,
                                var_node,
                            } => {
                                let base = (reg as usize) * 8;
                                for k in 0..width.byte_len() {
                                    core.regs[base + k] = AbsByte::PubExpr {
                                        node: var_node,
                                        byte_idx: k as u8,
                                    };
                                }
                            }
                        }
                        cur_var += 1;
                        st_promote = Some(prom);
                    }
                }
                let branch_b_res = if self.m3.is_some() && !cur_prs.is_empty() {
                    secrecy_pub_ranges::try_step_secrecy_branch_b(
                        fn_name,
                        regions,
                        &self.current_region_invs,
                        self.rdata_base,
                        self.rdata,
                        &mut dag,
                        &mut ctx,
                        &mut block_fresh_vars,
                        num_entry_vars,
                        &mut cur_var,
                        &mut core,
                        &ov_buf,
                        ov_len,
                        &cur_prs,
                        inst,
                        inst_len,
                    )
                } else {
                    None
                };
                let b3_hint = if self.m3.is_some() && branch_b_res.is_none() && st_promote.is_none()
                {
                    try_step_b3_shift_imm_byte_zero(&mut core, inst, inst_len as u64)
                } else {
                    None
                };
                let b7b_hint = if self.m3.is_some()
                    && branch_b_res.is_none()
                    && st_promote.is_none()
                    && b3_hint.is_none()
                {
                    try_step_b7b_alu_zero(&mut core, inst, inst_len as u64)
                } else {
                    None
                };
                let b7a_hint = if self.m3.is_some()
                    && branch_b_res.is_none()
                    && st_promote.is_none()
                    && b3_hint.is_none()
                    && b7b_hint.is_none()
                {
                    try_step_b7a_mixed_pub_prefix_load(
                        regions,
                        self.rdata_base,
                        self.rdata,
                        &mut dag,
                        &mut ctx,
                        &mut block_fresh_vars,
                        &mut cur_var,
                        &mut core,
                        &ov_buf[..ov_len],
                        inst,
                        inst_len as u64,
                    )
                } else {
                    None
                };
                let (hint, cur_pub_range_load, cur_pub_range_write, cur_survives) = if let Some((
                    b_hint,
                    prac,
                )) =
                    branch_b_res
                {
                    (b_hint, Some(prac), None, Vec::new())
                } else if let Some(b3_h) = b3_hint {
                    (b3_h, None, None, Vec::new())
                } else if let Some(b7b_h) = b7b_hint {
                    (b7b_h, None, None, Vec::new())
                } else if let Some(b7a_h) = b7a_hint {
                    (b7a_h, None, None, Vec::new())
                } else {
                    let n_before = dag.nodes.len();
                    let in_simd =
                        ymm_state.is_some() || slots.iter().any(|s| s.entry_ymm.is_some());
                    let mut hint = if in_simd && !matches!(inst, X86Inst::Simd(_)) {
                        crate::explorer::inst_hint::build_inst_hint_in_simd(
                            &mut dag,
                            &mut ctx,
                            &mut block_fresh_vars,
                            &mut assumptions,
                            regions,
                            &self.current_region_invs,
                            self.rdata_base,
                            self.rdata,
                            &core,
                            &ov_buf[..ov_len],
                            inst,
                            inst_len,
                            single_trace_pub_rng,
                            self.m2.is_some(),
                            self.m3.is_some(),
                        )
                    } else {
                        build_inst_hint(
                            &mut dag,
                            &mut ctx,
                            &mut block_fresh_vars,
                            &mut assumptions,
                            regions,
                            &self.current_region_invs,
                            self.rdata_base,
                            self.rdata,
                            &core,
                            &ov_buf[..ov_len],
                            inst,
                            inst_len,
                            single_trace_pub_rng,
                            self.m2.is_some(),
                            self.m3.is_some(),
                        )
                    }
                    .map_err(|e| format!("{fn_name}: {e}"))?;
                    if dag.nodes.len() > n_before + 40
                        && fn_name.contains("select_window")
                        && std::env::var("M1_FILTER").is_ok()
                    {
                        eprintln!(
                            "[DBG NODES] {fn_name} @ 0x{:x} ({inst:?}): +{} nodes (total {})",
                            core.rip,
                            dag.nodes.len() - n_before,
                            dag.nodes.len()
                        );
                    }
                    hint.st_promote = st_promote;
                    let bctx = StepBlockCtx {
                        num_entry_vars,
                        fresh_vars: &block_fresh_vars,
                        region_invs: &self.current_region_invs,
                    };
                    let mut bound_load: Option<FreshLoadBind> = None;
                    let pre_step_ovs: Vec<TrackedMemByte> = if self.m3.is_some() {
                        ov_buf[..ov_len].to_vec()
                    } else {
                        Vec::new()
                    };
                    let pre_step_cur_var = cur_var;
                    let is_st_hw_rng = single_trace_pub_rng
                        && matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. })
                        && hint.res_hi_node.is_some();
                    let ok = if is_st_hw_rng {
                        step_sym_hw_rng_single_trace(
                            &dag.nodes,
                            dag.num_vars,
                            regions,
                            &ctx.steps,
                            self.rdata_base,
                            self.rdata,
                            &mut core,
                            &ov_buf,
                            ov_len,
                            bctx,
                            &mut cur_var,
                            inst,
                            inst_len as u64,
                            &hint,
                        )
                    } else if is_ext_nonterm_inst(inst) {
                        step_sym_ext_inst(
                            &dag.nodes,
                            dag.num_vars,
                            regions,
                            &ctx.steps,
                            self.rdata_base,
                            self.rdata,
                            &mut core,
                            &ov_buf,
                            ov_len,
                            bctx,
                            &mut cur_var,
                            inst,
                            inst_len as u64,
                            &hint,
                        )
                    } else if let X86Inst::Simd(si) = inst {
                        if ymm_state.is_none() {
                            ymm_state =
                                Some(Box::new(uws_x86_ct::symbolic::simd::make_simd_entry_ymm()));
                            if slots[b_idx].entry_ymm.is_none() {
                                slots[b_idx].entry_ymm = Some(Box::new(
                                    uws_x86_ct::symbolic::simd::make_simd_entry_ymm(),
                                ));
                            }
                        }
                        let cur_var_before = cur_var;
                        let saved_fv_len = block_fresh_vars.len();
                        let saved_nodes_len = dag.nodes.len();
                        let saved_num_vars = dag.num_vars;
                        let prealloc = if cur_var == dag.num_vars
                            && saved_fv_len == (cur_var.saturating_sub(num_entry_vars) as usize)
                            && dag.num_vars <= u16::MAX - 8
                            && dag.nodes.len() + 8 <= u16::MAX as usize
                        {
                            for _ in 0..8 {
                                block_fresh_vars.push(FreshVarDecl::Unconstrained);
                                let _ = dag.alloc_var();
                            }
                            8usize
                        } else {
                            0usize
                        };
                        let simd_bctx = StepBlockCtx {
                            num_entry_vars,
                            fresh_vars: &block_fresh_vars,
                            region_invs: &self.current_region_invs,
                        };
                        let ymm_mut = ymm_state.as_mut().expect("ymm initialized");
                        let s_ok = uws_x86_ct::symbolic::simd::step_sym_simd_inst(
                            &dag.nodes,
                            dag.num_vars,
                            regions,
                            &ctx.steps,
                            self.rdata_base,
                            self.rdata,
                            &mut core,
                            ymm_mut,
                            &mut ov_buf,
                            &mut ov_len,
                            simd_bctx,
                            &mut cur_var,
                            si,
                            inst_len as u64,
                            &hint,
                        );
                        let used = cur_var.saturating_sub(cur_var_before) as usize;
                        if prealloc > 0 && used <= prealloc {
                            block_fresh_vars.truncate(saved_fv_len + used);
                            dag.truncate_vars(
                                saved_nodes_len + used,
                                saved_num_vars + (used as u16),
                            );
                        } else {
                            while block_fresh_vars.len()
                                < (cur_var.saturating_sub(num_entry_vars) as usize)
                            {
                                block_fresh_vars.push(FreshVarDecl::Unconstrained);
                            }
                        }
                        s_ok
                    } else {
                        step_sym_inst(
                            &dag.nodes,
                            dag.num_vars,
                            regions,
                            &ctx.steps,
                            self.rdata_base,
                            self.rdata,
                            &mut core,
                            &mut ov_buf,
                            &mut ov_len,
                            bctx,
                            &mut cur_var,
                            &mut bound_load,
                            inst,
                            inst_len as u64,
                            &hint,
                        )
                    };
                    if !ok {
                        let dst_reg_info = hint
                            .mem_dst
                            .and_then(|m| regions.get(m.region_idx as usize))
                            .copied();
                        let src_reg_bytes = match inst {
                            X86Inst::Mov {
                                width,
                                has_rex,
                                src_op: Operand::Reg(r),
                                ..
                            } => Some(read_reg_local(&core.regs, r, width, has_rex)),
                            _ => None,
                        };
                        let prov = match inst {
                            X86Inst::Mov {
                                src_op: Operand::Reg(r),
                                ..
                            } => reg_origins.get(r as usize).and_then(|o| o.as_ref()),
                            _ => None,
                        }
                        .map(|o| format!("; secret provenance: {}", fmt_origin(o, 0)))
                        .unwrap_or_default();
                        return Err(format!(
                            "{fn_name}: step_sym_inst rejected {inst:?} at 0x{:x} (ov_len={ov_len}, dst_reg={dst_reg_info:?}, src_aw={src_reg_bytes:?}, mem_dst={:?}, off_nd={:?}, addr_nd={:?}, invs={:?}){prov}",
                            core.rip,
                            hint.mem_dst,
                            hint.mem_dst
                                .and_then(|m| dag.nodes.get(m.off_node as usize).copied()),
                            hint.mem_dst
                                .and_then(|m| dag.nodes.get(m.addr_node as usize).copied()),
                            self.current_region_invs,
                        ));
                    }
                    // Update lightweight untrusted secret provenance for diagnostics.
                    let inst_rip = core.rip.saturating_sub(inst_len as u64);
                    let src_origin = if let Some(ms) = hint.mem_src {
                        Some(SecretOrigin::LoadedMem {
                            rip: inst_rip,
                            region_idx: ms.region_idx,
                            const_off: ms.const_off,
                        })
                    } else {
                        match inst {
                            X86Inst::Mov {
                                src_op: Operand::Reg(r),
                                ..
                            }
                            | X86Inst::AluBin {
                                src_op: Operand::Reg(r),
                                ..
                            } => reg_origins
                                .get(r as usize)
                                .and_then(|o| o.as_ref())
                                .cloned()
                                .map(|from| SecretOrigin::Derived {
                                    rip: inst_rip,
                                    from: Box::new(from),
                                }),
                            _ => None,
                        }
                    };
                    let dst_reg_opt = match inst {
                        X86Inst::Mov {
                            dst: RegOrMem::Reg(r),
                            ..
                        }
                        | X86Inst::AluBin {
                            dst: RegOrMem::Reg(r),
                            ..
                        }
                        | X86Inst::Movzx { dst_reg: r, .. }
                        | X86Inst::Movsx { dst_reg: r, .. } => Some(r),
                        _ => None,
                    };
                    if let Some(dr) = dst_reg_opt {
                        let r = dr as usize;
                        if r < 16 {
                            let is_sec = core.regs[r * 8..(r + 1) * 8]
                                .iter()
                                .any(|b| matches!(b, AbsByte::Secret));
                            if is_sec {
                                if let Some(ref o) = src_origin {
                                    reg_origins[r] = Some(o.clone());
                                }
                            } else {
                                reg_origins[r] = None;
                            }
                        }
                    }
                    let flags_sec = [
                        core.flags.cf,
                        core.flags.pf,
                        core.flags.af,
                        core.flags.zf,
                        core.flags.sf,
                        core.flags.of,
                    ]
                    .iter()
                    .any(|f| matches!(f, AbsFlag::Secret));
                    if flags_sec {
                        if let Some(o) = src_origin.or_else(|| {
                            dst_reg_opt
                                .and_then(|dr| reg_origins.get(dr as usize))
                                .and_then(|o| o.as_ref())
                                .cloned()
                        }) {
                            flag_origin = Some(o);
                        }
                    } else {
                        flag_origin = None;
                    }
                    if self.m3.is_some() {
                        if let Some((w, mc)) =
                            uws_x86_ct::symbolic::release::m3_inst_write_mem_cert(inst, &hint)
                        {
                            if let Some(c_off) = mc.const_off {
                                for k in 0..(w.byte_len() as u32) {
                                    if let Some(off) = c_off.checked_add(k) {
                                        self.current_fn_written_offs.insert((mc.region_idx, off));
                                    }
                                }
                            } else if let Some(slot) = self
                                .current_fn_written_sym_regions
                                .get_mut(mc.region_idx as usize)
                            {
                                *slot = true;
                            }
                        }
                    }
                    let (prw, survives) = if self.m3.is_some() {
                        if let Some(w_cert) = secrecy_pub_ranges::try_step_pub_mov_write(
                            &mut dag,
                            &mut ctx,
                            regions,
                            &pre_regs,
                            &pre_step_ovs,
                            pre_step_cur_var,
                            inst,
                            &hint,
                            &mut cur_prs,
                        ) {
                            (Some(w_cert), Vec::new())
                        } else {
                            let s = secrecy_pub_ranges::filter_pub_ranges_on_store(
                                &mut dag,
                                &mut ctx,
                                &pre_regs,
                                inst,
                                &hint,
                                &mut cur_prs,
                            );
                            (None, s)
                        }
                    } else {
                        (None, Vec::new())
                    };
                    (hint, None, prw, survives)
                };
                // Simplify LLVM bottom-tested loop trip-count idiom `cmp $1, %r; mov %r, %t; adc $0, %t`:
                // when `1 <= x`, prove `FlagEq(Cf(Cmp(x, 1)), false)` and `Eq(Adc(x, 0, Cf), x)` so the
                // loop header sees the exact trip count `x` (and all its upper bounds).
                if let X86Inst::AluBin {
                    bin_op: AluOp::Adc,
                    width: Width::W64,
                    dst: RegOrMem::Reg(r),
                    src_op: Operand::Imm(0),
                    ..
                } = inst
                {
                    if let Some(adc_n) = raw_word_node_w64(&mut dag, &core.regs, r) {
                        let old_len = ctx.steps.len();
                        if ctx.try_prove_adc_zero_eq(&mut dag, adc_n).is_some() {
                            ctx.saturate_from(&mut dag, old_len);
                        }
                    }
                }
                let is_loop_latch_target = self.m2.is_some()
                    && self.cfg_jump_targets.contains(&core.rip)
                    && loop_scope.is_some_and(|h_idx| {
                        let h_rip = slots[h_idx as usize].entry_core.rip;
                        slots[h_idx as usize].is_loop_header
                            && core.rip != h_rip
                            && self.block_directly_jumps_to(core.rip, h_rip)
                    });
                let is_prejoin_target = self
                    .prejoin_state
                    .as_ref()
                    .is_some_and(|p| p.join_rip == core.rip && p.loop_scope == loop_scope);
                let next_is_m3_hlt_drop = self.m3.is_some()
                    && !cur_prs.is_empty()
                    && decode_at_rip(self.code_base, self.code, core.rip)
                        .is_ok_and(|(ni, _)| matches!(ni, X86Inst::Hlt));
                let next_is_m3_dyn_stack_store = self.m3.is_some()
                    && !is_ext_nonterm_inst(inst)
                    && st_promote.is_none()
                    && cur_pub_range_load.is_none()
                    && cur_pub_range_write.is_none()
                    && cur_survives.is_empty()
                    && cur_releases.is_empty()
                    && pre_inst_cur_var == cur_var
                    && cur_prs.len() < MAX_PUB_RANGES
                    && uws_x86_ct::symbolic::release::m3_inst_write_mem_cert(inst, &hint).is_none()
                    && {
                        let upcoming = collect_dyn_stack_store_upcoming_disps(
                            self.code_base,
                            self.code,
                            core.rip,
                        );
                        if upcoming.is_empty() {
                            false
                        } else if let Some(rsp_raw) =
                            raw_word_node_w64(&mut dag, &core.regs, REG_RSP)
                        {
                            if let Some((0, Some(sp_off), _)) =
                                classify_caller_ptr(&mut dag, &mut ctx, regions, rsp_raw)
                            {
                                upcoming.iter().any(|&disp| {
                                    let Some(want_off) = (sp_off as i64)
                                        .checked_add(disp)
                                        .and_then(|v| u32::try_from(v).ok())
                                    else {
                                        return false;
                                    };
                                    let is_pub_ov = matches!(
                                        lookup_override_local(&ov_buf[..ov_len], 0, want_off),
                                        Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                    );
                                    let covered = cur_prs.iter().any(|pr| {
                                        pr.region_idx == 0
                                            && dag
                                                .const_of(pr.off_node)
                                                .zip(dag.const_of(pr.len_node))
                                                .is_some_and(|(p_off, p_len)| {
                                                    let w = want_off as u64;
                                                    p_off <= w && w - p_off < p_len
                                                })
                                    });
                                    is_pub_ov && !covered
                                })
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    };
                // In M3 code with large unrolled arithmetic blocks (e.g.
                // `sha256::compress_block@pub`), abstract live non-pointer `PubExpr`s in
                // registers and memory overrides into fresh child block variables via a
                // `Fallthrough` split before hitting `MAX_BLOCK_NODES = 4096`.
                if self.m3.is_some()
                    && !in_simd_leaf
                    && dag.nodes.len() >= 2000
                    && !is_ext_nonterm_inst(inst)
                    && st_promote.is_none()
                    && !inst_hints.is_empty()
                    && cur_survives.is_empty()
                    && !self.loop_header_rips.contains(&core.rip)
                    && !is_loop_latch_target
                    && !is_prejoin_target
                    && !next_is_m3_hlt_drop
                    && decode_at_rip(self.code_base, self.code, core.rip).is_ok_and(|(ni, _)| {
                        !matches!(
                            ni,
                            X86Inst::Jcc { .. }
                                | X86Inst::Cmovcc { .. }
                                | X86Inst::Setcc { .. }
                                | X86Inst::AluBin {
                                    bin_op: AluOp::Adc | AluOp::Sbb,
                                    ..
                                }
                        )
                    })
                {
                    let cur_ovs = ov_buf[..ov_len].to_vec();
                    let rsp_lo = (REG_RSP as usize) * 8;
                    let rsp_hi = rsp_lo + 8;
                    let entry_limit = slots[b_idx].entry_node_len as usize;
                    let is_abs_cand = |d: &SymDag, node: u16| -> bool {
                        if (node as usize) < entry_limit {
                            return false;
                        }
                        match d.nodes[node as usize] {
                            SymNode::Var(_) | SymNode::Const(_) => false,
                            SymNode::AluVal {
                                bin_op: AluOp::Add | AluOp::Sub,
                                a,
                                b,
                                ..
                            } if (matches!(d.nodes[a as usize], SymNode::Var(_))
                                && matches!(d.nodes[b as usize], SymNode::Const(_)))
                                || (matches!(d.nodes[b as usize], SymNode::Var(_))
                                    && matches!(d.nodes[a as usize], SymNode::Const(_))) =>
                            {
                                false
                            }
                            _ => true,
                        }
                    };
                    let mut src_to_child: HashMap<u16, u16> =
                        (0..func_nodes.len() as u16).map(|i| (i, i)).collect();
                    let mut child_dag = SymDag::from_nodes(dag.num_vars, func_nodes.to_vec());
                    let mut abs_vars: Vec<u16> = Vec::new();
                    for bi in 0..128 {
                        if bi >= rsp_lo && bi < rsp_hi {
                            continue;
                        }
                        if let AbsByte::PubExpr { node, .. } = core.regs[bi] {
                            if !src_to_child.contains_key(&node)
                                && is_abs_cand(&dag, node)
                                && classify_caller_ptr(&mut dag, &mut ctx, regions, node).is_none()
                            {
                                let v = child_dag.num_vars;
                                child_dag.num_vars += 1;
                                let c_n = child_dag.var(v);
                                abs_vars.push(node);
                                src_to_child.insert(node, c_n);
                            }
                        }
                    }
                    for ov in &cur_ovs {
                        if let AbsByte::PubExpr { node, .. } = ov.val {
                            if !src_to_child.contains_key(&node)
                                && is_abs_cand(&dag, node)
                                && classify_caller_ptr(&mut dag, &mut ctx, regions, node).is_none()
                            {
                                let v = child_dag.num_vars;
                                child_dag.num_vars += 1;
                                let c_n = child_dag.var(v);
                                abs_vars.push(node);
                                src_to_child.insert(node, c_n);
                            }
                        }
                    }
                    let mut var_subst: Vec<u16> = (0..dag.num_vars).map(|v| dag.var(v)).collect();
                    var_subst.extend(abs_vars);
                    let map_byte = |b: AbsByte,
                                    sd: &SymDag,
                                    cd: &mut SymDag,
                                    m: &mut HashMap<u16, u16>|
                     -> AbsByte {
                        match b {
                            AbsByte::PubExpr { node, byte_idx } => AbsByte::PubExpr {
                                node: copy_src_node_into(&sd.nodes, node, cd, m),
                                byte_idx,
                            },
                            other => other,
                        }
                    };
                    let mut child_regs = core.regs;
                    for rb in &mut child_regs {
                        *rb = map_byte(*rb, &dag, &mut child_dag, &mut src_to_child);
                    }
                    let child_df = match core.flags.df {
                        AbsFlag::Sym(n) => AbsFlag::Sym(copy_src_node_into(
                            &dag.nodes,
                            n,
                            &mut child_dag,
                            &mut src_to_child,
                        )),
                        other => other,
                    };
                    let child_if = match core.flags.if_flag {
                        AbsFlag::Sym(n) => AbsFlag::Sym(copy_src_node_into(
                            &dag.nodes,
                            n,
                            &mut child_dag,
                            &mut src_to_child,
                        )),
                        other => other,
                    };
                    let child_core = SymCoreState {
                        rip: core.rip,
                        regs: child_regs,
                        flags: SymFlags {
                            cf: AbsFlag::Secret,
                            pf: AbsFlag::Secret,
                            af: AbsFlag::Secret,
                            zf: AbsFlag::Secret,
                            sf: AbsFlag::Secret,
                            of: AbsFlag::Secret,
                            df: child_df,
                            if_flag: child_if,
                        },
                    };
                    let child_ovs: Vec<TrackedMemByte> = cur_ovs
                        .iter()
                        .map(|ov| TrackedMemByte {
                            region_idx: ov.region_idx,
                            off: ov.off,
                            val: map_byte(ov.val, &dag, &mut child_dag, &mut src_to_child),
                        })
                        .collect();
                    let child_prs: Vec<PubMemRange> = cur_prs
                        .iter()
                        .map(|pr| PubMemRange {
                            region_idx: pr.region_idx,
                            off_node: copy_src_node_into(
                                &dag.nodes,
                                pr.off_node,
                                &mut child_dag,
                                &mut src_to_child,
                            ),
                            len_node: copy_src_node_into(
                                &dag.nodes,
                                pr.len_node,
                                &mut child_dag,
                                &mut src_to_child,
                            ),
                        })
                        .collect();
                    let kept_assumptions: Vec<Constraint> = assumptions
                        .iter()
                        .filter(|&&c| {
                            let mut all_entry = true;
                            crate::explorer::state::for_each_constraint_root(c, |nid| {
                                if (nid as usize) >= entry_limit {
                                    all_entry = false;
                                }
                            });
                            all_entry
                        })
                        .map(|&c| {
                            let mut mc = |n: u16| -> u16 {
                                copy_src_node_into(&dag.nodes, n, &mut child_dag, &mut src_to_child)
                            };
                            match c {
                                Constraint::Eq { a, b } => Constraint::Eq { a: mc(a), b: mc(b) },
                                Constraint::Ult { a, b } => Constraint::Ult { a: mc(a), b: mc(b) },
                                Constraint::Ule { a, b } => Constraint::Ule { a: mc(a), b: mc(b) },
                                Constraint::Ne { a, b } => Constraint::Ne { a: mc(a), b: mc(b) },
                                Constraint::FlagEq { flag_node, val } => Constraint::FlagEq {
                                    flag_node: mc(flag_node),
                                    val,
                                },
                                Constraint::NoOverflowAdd { a, b } => {
                                    Constraint::NoOverflowAdd { a: mc(a), b: mc(b) }
                                }
                                Constraint::RegionValid { base, len } => Constraint::RegionValid {
                                    base: mc(base),
                                    len: mc(len),
                                },
                                Constraint::Disjoint { b1, l1, b2, l2 } => Constraint::Disjoint {
                                    b1: mc(b1),
                                    l1: mc(l1),
                                    b2: mc(b2),
                                    l2: mc(l2),
                                },
                                Constraint::DivValid {
                                    signed,
                                    w,
                                    lo,
                                    hi,
                                    div,
                                } => Constraint::DivValid {
                                    signed,
                                    w,
                                    lo: mc(lo),
                                    hi: mc(hi),
                                    div: mc(div),
                                },
                            }
                        })
                        .collect();
                    if child_dag.nodes.len() + 256 < dag.nodes.len() {
                        let child_entry_len = child_dag.nodes.len() as u16;
                        let child_num_vars = child_dag.num_vars;
                        let new_idx = slots.len() as u16;
                        slots.push(BlockSlot {
                            num_vars: child_num_vars,
                            outer_vars: child_num_vars,
                            header_vars: Vec::new(),
                            entry_node_len: child_entry_len,
                            entry_nodes: std::rc::Rc::new(child_dag.nodes),
                            assumptions: kept_assumptions,
                            entry_core: child_core,
                            entry_overrides: child_ovs,
                            loop_scope,
                            parent_loop_scope: loop_scope,
                            rep_done_slot: None,
                            is_loop_header: false,
                            widen_count: 0,
                            widen_patches: Vec::new(),
                            failed_widens: Vec::new(),
                            explored: false,
                            entry_pub_ranges: child_prs,
                            entry_ymm: ymm_state.as_deref().map(|y| {
                                Box::new(sanitize_ymm_for_entry(y, func_nodes.len() as u16))
                            }),
                            final_block: None,
                        });
                        let (mut edge_ctx, edge_hyps, edge_hyp_sources) =
                            build_edge_deduction_ctx_ext(&mut dag, &ctx, None, &[]);
                        let mut edge_prs = cur_prs.clone();
                        let (edge, edge_ranges) = build_edge_cert_to_slot(
                            num_func_vars,
                            &slots[new_idx as usize],
                            new_idx,
                            var_subst,
                            &mut dag,
                            &mut edge_ctx,
                            edge_hyps,
                            edge_hyp_sources,
                            &core,
                            &cur_ovs,
                        )
                        .and_then(|edge| {
                            finish_edge_with_secrecy_maps(
                                self.m3.is_some(),
                                &mut dag,
                                &mut edge_ctx,
                                edge,
                                &edge_prs,
                                &slots[new_idx as usize].entry_pub_ranges,
                            )
                        })
                        .map_err(|e| {
                            format!(
                                "{fn_name}: mid-block DAG split edge to {new_idx} @ 0x{:x} failed: {e}",
                                core.rip
                            )
                        })?;
                        let _ = &mut edge_prs;
                        self.explore_block_dfs(
                            fn_name,
                            num_func_vars,
                            ret_addr_node,
                            func_nodes,
                            regions,
                            new_idx as usize,
                            ancestors,
                            slots,
                            ret_sites,
                        )?;
                        slots[b_idx].explored = true;
                        let m3_blk = self.m3.is_some().then(|| OwnedBlockReleaseCert {
                            entry_pub_ranges: slots[b_idx].entry_pub_ranges.clone(),
                            entry_untouched_regions: 0,
                            inst_certs: m3_inst_certs,
                            term_releases: cur_releases,
                            term_pub_range_load: cur_pub_range_load,
                            term_pub_range_write: cur_pub_range_write,
                            term_rep_strided_copy: None,
                            term_pub_range_ops: Vec::new(),
                            edge_ranges,
                            edge2_ranges: Vec::new(),
                            call_cert: None,
                            exit_ranges: Vec::new(),
                        });
                        slots[b_idx].final_block = Some(crate::explorer::OwnedCertifiedBlock::new(
                            OwnedBlockCert {
                                num_vars: dag.num_vars,
                                num_entry_vars,
                                num_entry_assumptions,
                                fresh_vars: block_fresh_vars,
                                entry_node_len: slots[b_idx].entry_node_len,
                                nodes: dag.nodes,
                                assumptions,
                                entry_core: slots[b_idx].entry_core,
                                entry_overrides: slots[b_idx].entry_overrides.clone(),
                                steps: ctx.steps,
                                inst_hints,
                                term: OwnedTermCert::Fallthrough {
                                    last_hint: hint,
                                    edge,
                                },
                            },
                            m3_blk,
                        ));
                        return Ok(());
                    }
                }
                if !is_ext_nonterm_inst(inst)
                    && st_promote.is_none()
                    && (self.loop_header_rips.contains(&core.rip)
                        || is_loop_latch_target
                        || is_prejoin_target
                        || next_is_m3_hlt_drop
                        || next_is_m3_dyn_stack_store
                        || (ov_len + 64 >= MAX_OVERRIDES && !inst_hints.is_empty()))
                {
                    if self.m3.is_some() && !cur_survives.is_empty() {
                        if let Some((w_w, mc_dst)) =
                            uws_x86_ct::symbolic::release::m3_inst_write_mem_cert(inst, &hint)
                        {
                            cur_prs = filter_rep_pub_ranges(&dag, w_w, &mc_dst, &pre_prs);
                        }
                    }
                    let cur_ovs = ov_buf[..ov_len].to_vec();
                    let mut fallthrough_pub_range_ops: Vec<PubRangeOp> = Vec::new();
                    if self.m3.is_some()
                        && !next_is_m3_hlt_drop
                        && (self.loop_header_rips.contains(&core.rip) || next_is_m3_dyn_stack_store)
                        && cur_pub_range_load.is_none()
                        && cur_pub_range_write.is_none()
                        && cur_survives.is_empty()
                        && cur_releases.is_empty()
                        && pre_inst_cur_var == cur_var
                        && uws_x86_ct::symbolic::release::m3_inst_write_mem_cert(inst, &hint)
                            .is_none()
                    {
                        let mut disps: Vec<i64> = Vec::new();
                        let mut scan_rip = core.rip;
                        for _ in 0..24 {
                            let Ok((si, slen)) = decode_at_rip(self.code_base, self.code, scan_rip)
                            else {
                                break;
                            };
                            let mut check_ma = |ma: MemAddr| {
                                if !ma.rip_rel && ma.base == Some(REG_RSP) && ma.index.is_some() {
                                    if !disps.contains(&ma.disp) {
                                        disps.push(ma.disp);
                                    }
                                }
                            };
                            match si {
                                X86Inst::Mov { dst, src_op, .. } => {
                                    if let RegOrMem::Mem(ma) = dst {
                                        check_ma(ma);
                                    }
                                    if let Operand::Mem(ma) = src_op {
                                        check_ma(ma);
                                    }
                                }
                                X86Inst::Movzx {
                                    src: RegOrMem::Mem(ma),
                                    ..
                                }
                                | X86Inst::Movsx {
                                    src: RegOrMem::Mem(ma),
                                    ..
                                }
                                | X86Inst::Cmovcc {
                                    src: RegOrMem::Mem(ma),
                                    ..
                                }
                                | X86Inst::Div {
                                    src: RegOrMem::Mem(ma),
                                    ..
                                }
                                | X86Inst::Push {
                                    src_op: Operand::Mem(ma),
                                }
                                | X86Inst::BitTest {
                                    base: RegOrMem::Mem(ma),
                                    ..
                                }
                                | X86Inst::AluUnary {
                                    dst: RegOrMem::Mem(ma),
                                    ..
                                } => check_ma(ma),
                                X86Inst::AluBin { dst, src_op, .. } => {
                                    if let RegOrMem::Mem(ma) = dst {
                                        check_ma(ma);
                                    }
                                    if let Operand::Mem(ma) = src_op {
                                        check_ma(ma);
                                    }
                                }
                                X86Inst::Lea { addr: src, .. } => {
                                    if !src.rip_rel
                                        && src.base == Some(REG_RSP)
                                        && src.index.is_none()
                                        && !disps.contains(&src.disp)
                                        && disps.len() < 8
                                    {
                                        disps.push(src.disp);
                                    }
                                }
                                _ => {}
                            }
                            if matches!(
                                si,
                                X86Inst::Ret
                                    | X86Inst::Ud2
                                    | X86Inst::Hlt
                                    | X86Inst::Iretq
                                    | X86Inst::Call { .. }
                                    | X86Inst::Jmp { .. }
                            ) {
                                break;
                            }
                            scan_rip = scan_rip.wrapping_add(slen as u64);
                        }
                        if next_is_m3_dyn_stack_store {
                            for disp in collect_dyn_stack_store_upcoming_disps(
                                self.code_base,
                                self.code,
                                core.rip,
                            ) {
                                if !disps.contains(&disp) {
                                    disps.push(disp);
                                }
                            }
                        }
                        if !disps.is_empty() {
                            if let Some(rsp_raw) = raw_word_node_w64(&mut dag, &core.regs, REG_RSP)
                            {
                                if let Some((0, Some(sp_off), _)) =
                                    classify_caller_ptr(&mut dag, &mut ctx, regions, rsp_raw)
                                {
                                    for &disp in &disps {
                                        if cur_prs.len() >= MAX_PUB_RANGES {
                                            break;
                                        }
                                        if let Some(want_off) = (sp_off as i64)
                                            .checked_add(disp)
                                            .and_then(|v| u64::try_from(v).ok())
                                        {
                                            secrecy_pub_ranges::try_synthesize_b4b_promote_ovs(
                                                &mut dag,
                                                &mut ctx,
                                                regions,
                                                &cur_ovs,
                                                &mut cur_prs,
                                                &mut fallthrough_pub_range_ops,
                                                0,
                                                Some(want_off),
                                                Some(1),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        if !cur_prs.is_empty() {
                            let stack_has_sym = !disps.is_empty()
                                && cur_prs.iter().any(|p| {
                                    p.region_idx == 0
                                        && (dag.const_of(p.off_node).is_none()
                                            || dag.const_of(p.len_node).is_none())
                                });
                            let mut pr_ridxs: Vec<u8> =
                                cur_prs.iter().map(|p| p.region_idx).collect();
                            pr_ridxs.sort_unstable();
                            pr_ridxs.dedup();
                            for ridx in pr_ridxs {
                                if ridx == 0 && !stack_has_sym {
                                    continue;
                                }
                                secrecy_pub_ranges::try_synthesize_b4b_promote_adjacent_ovs(
                                    &mut dag,
                                    &mut ctx,
                                    regions,
                                    &cur_ovs,
                                    &mut cur_prs,
                                    &mut fallthrough_pub_range_ops,
                                    ridx,
                                );
                            }
                            if cur_prs.len() >= 2 {
                                secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                                    &mut dag,
                                    &mut ctx,
                                    regions,
                                    pre_inst_cur_var,
                                    &mut cur_prs,
                                    &mut fallthrough_pub_range_ops,
                                );
                                if !disps.is_empty() {
                                    secrecy_pub_ranges::try_synthesize_b4a_merge_region_symbolic(
                                        &mut dag,
                                        &mut ctx,
                                        regions,
                                        pre_inst_cur_var,
                                        &mut cur_prs,
                                        &mut fallthrough_pub_range_ops,
                                        0,
                                    );
                                }
                            }
                        }
                    }
                    if self.m3.is_some()
                        && !next_is_m3_hlt_drop
                        && is_straight_line_epilogue(self.code_base, self.code, core.rip)
                    {
                        for (ridx, reg) in regions.iter().enumerate() {
                            if matches!(reg.kind, RegionKind::BufferRw)
                                && !reg.is_dma
                                && matches!(
                                    reg.default_class,
                                    RegionDefault::Secret
                                        | RegionDefault::StridedSecretRanges { .. }
                                )
                            {
                                secrecy_pub_ranges::try_synthesize_b4b_promote_written_ovs(
                                    &mut dag,
                                    &mut ctx,
                                    regions,
                                    &cur_ovs,
                                    &mut cur_prs,
                                    &mut fallthrough_pub_range_ops,
                                    ridx as u8,
                                    &self.current_fn_written_offs,
                                    self.current_fn_written_sym_regions
                                        .get(ridx)
                                        .copied()
                                        .unwrap_or(false),
                                    &slots[0].entry_overrides,
                                );
                            }
                        }
                        if cur_prs.len() >= 2 {
                            secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                                &mut dag,
                                &mut ctx,
                                regions,
                                cur_var,
                                &mut cur_prs,
                                &mut fallthrough_pub_range_ops,
                            );
                            for (ridx, reg) in regions.iter().enumerate() {
                                if matches!(reg.kind, RegionKind::BufferRw)
                                    && cur_prs
                                        .iter()
                                        .filter(|p| p.region_idx == ridx as u8)
                                        .count()
                                        >= 2
                                {
                                    secrecy_pub_ranges::try_synthesize_b4a_merge_region_symbolic(
                                        &mut dag,
                                        &mut ctx,
                                        regions,
                                        cur_var,
                                        &mut cur_prs,
                                        &mut fallthrough_pub_range_ops,
                                        ridx as u8,
                                    );
                                }
                            }
                        }
                    }
                    let mut edge_prs = if next_is_m3_hlt_drop {
                        Vec::new()
                    } else {
                        cur_prs.clone()
                    };
                    let fallthrough_ops_arg = if next_is_m3_hlt_drop {
                        None
                    } else {
                        self.m3
                            .is_some()
                            .then_some((&mut fallthrough_pub_range_ops, true))
                    };
                    let (edge, edge_ranges) = self.resolve_or_explore_edge_secrecy(
                        fn_name,
                        num_func_vars,
                        ret_addr_node,
                        func_nodes,
                        regions,
                        &mut dag,
                        &assumptions,
                        &mut ctx,
                        None,
                        &core,
                        &cur_ovs,
                        loop_scope,
                        ancestors,
                        slots,
                        ret_sites,
                        &mut edge_prs,
                        fallthrough_ops_arg,
                        ymm_state.as_deref(),
                    )?;
                    slots[b_idx].explored = true;
                    let m3_blk = self.m3.is_some().then(|| OwnedBlockReleaseCert {
                        entry_pub_ranges: slots[b_idx].entry_pub_ranges.clone(),
                        entry_untouched_regions: 0,
                        inst_certs: m3_inst_certs,
                        term_releases: cur_releases,
                        term_pub_range_load: cur_pub_range_load,
                        term_pub_range_write: cur_pub_range_write,
                        term_rep_strided_copy: None,
                        term_pub_range_ops: fallthrough_pub_range_ops,
                        edge_ranges,
                        edge2_ranges: Vec::new(),
                        call_cert: None,
                        exit_ranges: Vec::new(),
                    });
                    slots[b_idx].final_block = Some(crate::explorer::OwnedCertifiedBlock::new(
                        OwnedBlockCert {
                            num_vars: dag.num_vars,
                            num_entry_vars,
                            num_entry_assumptions,
                            fresh_vars: block_fresh_vars,
                            entry_node_len: slots[b_idx].entry_node_len,
                            nodes: dag.nodes,
                            assumptions,
                            entry_core: slots[b_idx].entry_core,
                            entry_overrides: slots[b_idx].entry_overrides.clone(),
                            steps: ctx.steps,
                            inst_hints,
                            term: OwnedTermCert::Fallthrough {
                                last_hint: hint,
                                edge,
                            },
                        },
                        m3_blk,
                    ));
                    return Ok(());
                }
                if self.m3.is_some() {
                    m3_inst_certs.push(OwnedInstReleaseCert {
                        releases: cur_releases,
                        pub_range_load: cur_pub_range_load,
                        pub_range_write: cur_pub_range_write,
                        secret_store_survive: cur_survives,
                    });
                }
                inst_hints.push(hint);
                if inst_hints.len() > 2048 {
                    return Err(format!(
                        "{fn_name}: basic block exceeded 2048 straight-line insts"
                    ));
                }
                continue;
            }

            // Terminator instruction reached!
            if matches!(inst, X86Inst::Jcc { .. }) && !block_flag_consts.is_empty() {
                self.last_flag_consts = block_flag_consts;
            }
            let cur_ovs = ov_buf[..ov_len].to_vec();
            let mut term_edge_ranges: Vec<M3EdgeRangeMap> = Vec::new();
            let mut term_edge2_ranges: Vec<M3EdgeRangeMap> = Vec::new();
            let mut term_pub_range_load: Option<PubRangeAccessCert> = None;
            let mut term_pub_range_write: Option<PubRangeWriteCert> = None;
            let mut term_rep_strided_copy: Option<M3RepStridedCopyCert> = None;
            let mut term_pub_range_ops: Vec<PubRangeOp> = Vec::new();
            let mut term_call_cert: Option<OwnedCallReleaseCert> = None;
            let term = match inst {
                X86Inst::Jmp { target } => {
                    if self.m3.is_some()
                        && cur_prs.len() >= 2
                        && !(slots[0].entry_pub_ranges.len() >= 2 && cur_prs.len() <= 5)
                    {
                        secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                            &mut dag,
                            &mut ctx,
                            regions,
                            cur_var,
                            &mut cur_prs,
                            &mut term_pub_range_ops,
                        );
                    }
                    if self.m3.is_some() && cur_prs.len() < MAX_PUB_RANGES {
                        let upcoming =
                            collect_jmp_target_dyn_stack_disps(self.code_base, self.code, target);
                        if !upcoming.is_empty() {
                            if let Some(rsp_raw) = raw_word_node_w64(&mut dag, &core.regs, REG_RSP)
                            {
                                if let Some((0, Some(sp_off), _)) =
                                    classify_caller_ptr(&mut dag, &mut ctx, regions, rsp_raw)
                                {
                                    for disp in upcoming {
                                        if cur_prs.len() >= MAX_PUB_RANGES {
                                            break;
                                        }
                                        if let Some(want_off) = (sp_off as i64)
                                            .checked_add(disp)
                                            .and_then(|v| u64::try_from(v).ok())
                                        {
                                            secrecy_pub_ranges::try_synthesize_b4b_promote_ovs(
                                                &mut dag,
                                                &mut ctx,
                                                regions,
                                                &cur_ovs,
                                                &mut cur_prs,
                                                &mut term_pub_range_ops,
                                                0,
                                                Some(want_off),
                                                Some(1),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        if cur_prs.len() + 2 <= MAX_PUB_RANGES {
                            for r in 0u8..16u8 {
                                if r == REG_RSP || cur_prs.len() + 2 > MAX_PUB_RANGES {
                                    continue;
                                }
                                let Some(r_raw) = raw_word_node_w64(&mut dag, &core.regs, r) else {
                                    continue;
                                };
                                let Some((ridx, Some(reg_off), _)) =
                                    classify_caller_ptr(&mut dag, &mut ctx, regions, r_raw)
                                else {
                                    continue;
                                };
                                let Some(reg) = regions.get(ridx as usize).copied() else {
                                    continue;
                                };
                                if !matches!(
                                    reg.kind,
                                    RegionKind::StackFrame | RegionKind::BufferRw
                                ) || reg.is_dma
                                    || !matches!(reg.default_class, RegionDefault::Secret)
                                    || cur_ovs[..ov_len].iter().any(|ov| {
                                        ov.region_idx == ridx && matches!(ov.val, AbsByte::Param(_))
                                    })
                                {
                                    continue;
                                }
                                // Check whether `reg_off` starts a >= 32-byte contiguous public
                                // override run on `StackFrame` (`r0`) or `BufferRw`, e.g. a
                                // point/bignum/key-share struct carried across a loop header.
                                let mut run_len = 0u32;
                                while run_len < 256
                                    && reg_off.checked_add(run_len).is_some_and(|off| {
                                        matches!(
                                            lookup_override_local(&cur_ovs, ridx, off),
                                            Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                        )
                                    })
                                {
                                    run_len += 1;
                                }
                                if run_len >= 32 {
                                    secrecy_pub_ranges::try_synthesize_b4b_promote_ovs(
                                        &mut dag,
                                        &mut ctx,
                                        regions,
                                        &cur_ovs,
                                        &mut cur_prs,
                                        &mut term_pub_range_ops,
                                        ridx,
                                        Some(reg_off as u64),
                                        Some(run_len as u64),
                                    );
                                }
                            }
                        }
                    }
                    if self.m3.is_some()
                        && is_straight_line_epilogue(self.code_base, self.code, target)
                    {
                        for (ridx, reg) in regions.iter().enumerate() {
                            if matches!(reg.kind, RegionKind::BufferRw)
                                && !reg.is_dma
                                && matches!(
                                    reg.default_class,
                                    RegionDefault::Secret
                                        | RegionDefault::StridedSecretRanges { .. }
                                )
                            {
                                secrecy_pub_ranges::try_synthesize_b4b_promote_written_ovs(
                                    &mut dag,
                                    &mut ctx,
                                    regions,
                                    &cur_ovs,
                                    &mut cur_prs,
                                    &mut term_pub_range_ops,
                                    ridx as u8,
                                    &self.current_fn_written_offs,
                                    self.current_fn_written_sym_regions
                                        .get(ridx)
                                        .copied()
                                        .unwrap_or(false),
                                    &slots[0].entry_overrides,
                                );
                            }
                        }
                        if cur_prs.len() >= 2 {
                            secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                                &mut dag,
                                &mut ctx,
                                regions,
                                cur_var,
                                &mut cur_prs,
                                &mut term_pub_range_ops,
                            );
                            for (ridx, reg) in regions.iter().enumerate() {
                                if matches!(reg.kind, RegionKind::BufferRw)
                                    && cur_prs
                                        .iter()
                                        .filter(|p| p.region_idx == ridx as u8)
                                        .count()
                                        >= 2
                                {
                                    secrecy_pub_ranges::try_synthesize_b4a_merge_region_symbolic(
                                        &mut dag,
                                        &mut ctx,
                                        regions,
                                        cur_var,
                                        &mut cur_prs,
                                        &mut term_pub_range_ops,
                                        ridx as u8,
                                    );
                                }
                            }
                        }
                    }
                    let jmp_core = SymCoreState {
                        rip: target,
                        ..core
                    };
                    let mut tail_edge_opt: Option<(OwnedEdgeCert, Vec<M3EdgeRangeMap>)> = None;
                    if self.m2.is_some()
                        && loop_scope.is_none()
                        && target != slots[0].entry_core.rip
                        && self.symbols.iter().any(|(a, _)| *a == target)
                    {
                        let already_explored = slots.iter().any(|s| {
                            s.explored
                                && !s.is_loop_header
                                && s.entry_core.rip == target
                                && s.loop_scope.is_none()
                        });
                        let mut log_at_entry_rsp = false;
                        let mut log_vars_ok = false;
                        if !already_explored {
                            let at_entry_rsp = raw_word_node_w64(&mut dag, &jmp_core.regs, REG_RSP)
                                .is_some_and(|rsp_n| {
                                    rsp_n == regions[1].base_node
                                        || ctx
                                            .prove_eq(&mut dag, rsp_n, regions[1].base_node)
                                            .is_some()
                                });
                            log_at_entry_rsp = at_entry_rsp;
                            if at_entry_rsp {
                                let mut tail_core = jmp_core;
                                for r in [REG_RAX, REG_R10, REG_R11] {
                                    let b = (r as usize) * 8;
                                    for k in b..(b + 8) {
                                        tail_core.regs[k] = AbsByte::Secret;
                                    }
                                }
                                tail_core.flags.cf = AbsFlag::Secret;
                                tail_core.flags.pf = AbsFlag::Secret;
                                tail_core.flags.af = AbsFlag::Secret;
                                tail_core.flags.zf = AbsFlag::Secret;
                                tail_core.flags.sf = AbsFlag::Secret;
                                tail_core.flags.of = AbsFlag::Secret;
                                let tail_ovs: Vec<TrackedMemByte> = cur_ovs
                                    .iter()
                                    .copied()
                                    .filter(|ov| {
                                        if ov.region_idx == 0 {
                                            return false;
                                        }
                                        let r = regions[ov.region_idx as usize];
                                        matches!(r.kind, RegionKind::StackArgRo)
                                            || !matches!(r.default_class, RegionDefault::PubUnknown)
                                            || dag.const_of(r.len_node).is_some_and(|l| l <= 512)
                                    })
                                    .collect();
                                let tail_prs: Vec<uws_x86_ct::symbolic::cert::PubMemRange> =
                                    cur_prs
                                        .iter()
                                        .copied()
                                        .filter(|pr| {
                                            secrecy_pub_ranges::node_vars_within(
                                                &dag,
                                                pr.off_node,
                                                num_func_vars,
                                            ) && secrecy_pub_ranges::node_vars_within(
                                                &dag,
                                                pr.len_node,
                                                num_func_vars,
                                            )
                                        })
                                        .collect();
                                let (
                                    tail_nodes,
                                    tail_core_c,
                                    tail_ovs_c,
                                    tail_assumps_c,
                                    tail_prs_c,
                                ) = compact_block_entry_vars_with_pub_ranges(
                                    func_nodes.len(),
                                    Some(num_func_vars),
                                    &dag,
                                    &tail_core,
                                    &tail_ovs,
                                    &slots[0].assumptions,
                                    &tail_prs,
                                );
                                let vars_ok = !tail_nodes
                                    .iter()
                                    .any(|nd| matches!(nd, SymNode::Var(v) if *v >= num_func_vars));
                                log_vars_ok = vars_ok;
                                if vars_ok {
                                    let saved_slots = slots.clone();
                                    let saved_rets = ret_sites.clone();
                                    let saved_anc_len = ancestors.len();
                                    let saved_nodes_len = dag.nodes.len();
                                    let saved_ctx = ctx.clone();
                                    let saved_pending = self.pending_header_widen.clone();

                                    let new_idx = slots.len() as u16;
                                    slots.push(BlockSlot {
                                        num_vars: num_func_vars,
                                        outer_vars: num_func_vars,
                                        header_vars: Vec::new(),
                                        entry_node_len: tail_nodes.len() as u16,
                                        entry_nodes: std::rc::Rc::new(tail_nodes),
                                        assumptions: tail_assumps_c,
                                        entry_core: tail_core_c,
                                        entry_overrides: tail_ovs_c,
                                        loop_scope: None,
                                        parent_loop_scope: None,
                                        rep_done_slot: None,
                                        is_loop_header: false,
                                        widen_count: 0,
                                        widen_patches: Vec::new(),
                                        failed_widens: Vec::new(),
                                        explored: false,
                                        entry_pub_ranges: tail_prs_c,
                                        entry_ymm: ymm_state.as_deref().map(|y| {
                                            Box::new(sanitize_ymm_for_entry(
                                                y,
                                                func_nodes.len() as u16,
                                            ))
                                        }),
                                        final_block: None,
                                    });
                                    let (mut edge_ctx, edge_hyps, edge_hyp_sources) =
                                        build_edge_deduction_ctx_ext(&mut dag, &ctx, None, &[]);
                                    let id_subst: Vec<u16> =
                                        (0..num_func_vars).map(|v| dag.var(v)).collect();
                                    if let Ok((edge, m3_maps)) = build_edge_cert_to_slot(
                                        num_func_vars,
                                        &slots[new_idx as usize],
                                        new_idx,
                                        id_subst,
                                        &mut dag,
                                        &mut edge_ctx,
                                        edge_hyps,
                                        edge_hyp_sources,
                                        &jmp_core,
                                        &cur_ovs,
                                    )
                                    .and_then(|edge| {
                                        finish_edge_with_secrecy_maps(
                                            self.m3.is_some(),
                                            &mut dag,
                                            &mut edge_ctx,
                                            edge,
                                            &cur_prs,
                                            &slots[new_idx as usize].entry_pub_ranges,
                                        )
                                    }) {
                                        if self
                                            .explore_block_dfs(
                                                fn_name,
                                                num_func_vars,
                                                ret_addr_node,
                                                func_nodes,
                                                regions,
                                                new_idx as usize,
                                                ancestors,
                                                slots,
                                                ret_sites,
                                            )
                                            .is_ok()
                                        {
                                            tail_edge_opt = Some((edge, m3_maps));
                                        }
                                    }
                                    if tail_edge_opt.is_none() {
                                        *slots = saved_slots;
                                        *ret_sites = saved_rets;
                                        ancestors.truncate(saved_anc_len);
                                        dag.truncate(saved_nodes_len);
                                        ctx = saved_ctx;
                                        self.pending_header_widen = saved_pending;
                                    }
                                }
                            }
                        }
                        if self.trace_hot {
                            eprintln!(
                                "  [HOT TAIL] 0x{:x} -> {} @ 0x{:x} already_explored={} at_entry_rsp={} vars_ok={} used={}",
                                core.rip,
                                self.sym_name(target),
                                target,
                                already_explored,
                                log_at_entry_rsp,
                                log_vars_ok,
                                tail_edge_opt.is_some()
                            );
                        }
                    }
                    let (edge, edge_ranges) = match tail_edge_opt {
                        Some((e, r)) => (e, r),
                        None => self.resolve_or_explore_edge_secrecy(
                            fn_name,
                            num_func_vars,
                            ret_addr_node,
                            func_nodes,
                            regions,
                            &mut dag,
                            &assumptions,
                            &mut ctx,
                            None,
                            &jmp_core,
                            &cur_ovs,
                            loop_scope,
                            ancestors,
                            slots,
                            ret_sites,
                            &mut cur_prs,
                            self.m3.is_some().then_some((&mut term_pub_range_ops, true)),
                            ymm_state.as_deref(),
                        )?,
                    };
                    term_edge_ranges = edge_ranges;
                    OwnedTermCert::Jmp(edge)
                }

                X86Inst::Jcc { cc, target } => {
                    if self.m3.is_some()
                        && cur_prs.len() >= 2
                        && !(slots[0].entry_pub_ranges.len() >= 2 && cur_prs.len() <= 5)
                    {
                        secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                            &mut dag,
                            &mut ctx,
                            regions,
                            cur_var,
                            &mut cur_prs,
                            &mut term_pub_range_ops,
                        );
                    }
                    let fallthrough = core.rip.wrapping_add(inst_len as u64);
                    if self.m3.is_some() && cur_prs.len() < MAX_PUB_RANGES {
                        let upcoming = collect_jmp_target_dyn_stack_disps(
                            self.code_base,
                            self.code,
                            fallthrough,
                        );
                        if !upcoming.is_empty() {
                            if let Some(rsp_raw) = raw_word_node_w64(&mut dag, &core.regs, REG_RSP)
                            {
                                if let Some((0, Some(sp_off), _)) =
                                    classify_caller_ptr(&mut dag, &mut ctx, regions, rsp_raw)
                                {
                                    for disp in upcoming {
                                        if cur_prs.len() >= MAX_PUB_RANGES {
                                            break;
                                        }
                                        if let Some(want_off) = (sp_off as i64)
                                            .checked_add(disp)
                                            .and_then(|v| u64::try_from(v).ok())
                                        {
                                            secrecy_pub_ranges::try_synthesize_b4b_promote_ovs(
                                                &mut dag,
                                                &mut ctx,
                                                regions,
                                                &cur_ovs,
                                                &mut cur_prs,
                                                &mut term_pub_range_ops,
                                                0,
                                                Some(want_off),
                                                Some(1),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let taken_core = SymCoreState {
                        rip: target,
                        ..core
                    };
                    let not_taken_core = SymCoreState {
                        rip: fallthrough,
                        ..core
                    };
                    let cond_res = ctx.prove_cond_pub(&mut dag, core.flags, cc);
                    if std::env::var("M1_FILTER").is_ok() && core.rip == 0x14003a809 {
                        eprintln!(
                            "[DBG 3a809] cond_res={cond_res:?} zf={:?} zf_node={:?}",
                            core.flags.zf,
                            match core.flags.zf {
                                AbsFlag::Sym(n) => dag.nodes.get(n as usize),
                                _ => None,
                            }
                        );
                    }
                    match cond_res {
                        None if self.m3.is_none()
                            && self.m2.as_ref().is_some_and(|m| m.single_trace_pub_rng) =>
                        {
                            // Single-trace M2 safety mode: verify both arms without a branch hypothesis!
                            let (taken_scope, not_taken_scope, explore_ft_first) = self
                                .classify_jcc_loop_scopes(
                                    target,
                                    fallthrough,
                                    loop_scope,
                                    ancestors,
                                    slots,
                                );
                            let prejoin_res = if ymm_state.is_none()
                                && taken_scope == loop_scope
                                && not_taken_scope == loop_scope
                            {
                                self.try_skip_if_prejoin(
                                    fn_name,
                                    num_func_vars,
                                    ret_addr_node,
                                    func_nodes,
                                    regions,
                                    &mut dag,
                                    &assumptions,
                                    &mut ctx,
                                    None,
                                    None,
                                    &taken_core,
                                    &not_taken_core,
                                    &cur_ovs,
                                    loop_scope,
                                    ancestors,
                                    slots,
                                    ret_sites,
                                )?
                            } else {
                                None
                            };
                            let explore_ft_first = if let Some(ps) = &self.prejoin_state {
                                if ps.loop_scope == loop_scope && ps.captured_slot.is_none() {
                                    if target == ps.join_rip {
                                        true
                                    } else if fallthrough == ps.join_rip {
                                        false
                                    } else {
                                        explore_ft_first
                                    }
                                } else {
                                    explore_ft_first
                                }
                            } else {
                                explore_ft_first
                            };
                            let (te, fe) = if let Some(pair) = prejoin_res {
                                pair
                            } else if explore_ft_first {
                                let mut fe = self.resolve_or_explore_edge(
                                    fn_name,
                                    num_func_vars,
                                    ret_addr_node,
                                    func_nodes,
                                    regions,
                                    &mut dag,
                                    &assumptions,
                                    &mut ctx,
                                    None,
                                    &not_taken_core,
                                    &cur_ovs,
                                    not_taken_scope,
                                    ancestors,
                                    slots,
                                    ret_sites,
                                    ymm_state.as_deref(),
                                )?;
                                let fe_w0 = slots[fe.target_block as usize].widen_patches.len();
                                let te = self.resolve_or_explore_edge(
                                    fn_name,
                                    num_func_vars,
                                    ret_addr_node,
                                    func_nodes,
                                    regions,
                                    &mut dag,
                                    &assumptions,
                                    &mut ctx,
                                    None,
                                    &taken_core,
                                    &cur_ovs,
                                    taken_scope,
                                    ancestors,
                                    slots,
                                    ret_sites,
                                    ymm_state.as_deref(),
                                )?;
                                let fe_patches: Vec<DiamondPatch> =
                                    slots[fe.target_block as usize].widen_patches[fe_w0..].to_vec();
                                for p in &fe_patches {
                                    apply_diamond_patch(&mut fe, p);
                                }
                                (te, fe)
                            } else {
                                let mut te = self.resolve_or_explore_edge(
                                    fn_name,
                                    num_func_vars,
                                    ret_addr_node,
                                    func_nodes,
                                    regions,
                                    &mut dag,
                                    &assumptions,
                                    &mut ctx,
                                    None,
                                    &taken_core,
                                    &cur_ovs,
                                    taken_scope,
                                    ancestors,
                                    slots,
                                    ret_sites,
                                    ymm_state.as_deref(),
                                )?;
                                let te_w0 = slots[te.target_block as usize].widen_patches.len();
                                let fe = self.resolve_or_explore_edge(
                                    fn_name,
                                    num_func_vars,
                                    ret_addr_node,
                                    func_nodes,
                                    regions,
                                    &mut dag,
                                    &assumptions,
                                    &mut ctx,
                                    None,
                                    &not_taken_core,
                                    &cur_ovs,
                                    not_taken_scope,
                                    ancestors,
                                    slots,
                                    ret_sites,
                                    ymm_state.as_deref(),
                                )?;
                                let te_patches: Vec<DiamondPatch> =
                                    slots[te.target_block as usize].widen_patches[te_w0..].to_vec();
                                for p in &te_patches {
                                    apply_diamond_patch(&mut te, p);
                                }
                                (te, fe)
                            };
                            OwnedTermCert::Jcc {
                                cond_node: None,
                                flag_eq_step: None,
                                taken_edge: Some(te),
                                not_taken_edge: Some(fe),
                            }
                        }
                        None => {
                            let prov = flag_origin
                                .as_ref()
                                .map(|o| format!("; secret provenance: {}", fmt_origin(o, 0)))
                                .unwrap_or_default();
                            return Err(format!(
                                "{fn_name}: secret-dependent branch {inst:?} at 0x{:x}{prov}",
                                core.rip
                            ));
                        }
                        Some((cp, cond_node, flag_eq_step)) => match cp {
                            AbsFlagPub::Const(true) => {
                                let (te, te_ranges) = self.resolve_or_explore_edge_secrecy(
                                    fn_name,
                                    num_func_vars,
                                    ret_addr_node,
                                    func_nodes,
                                    regions,
                                    &mut dag,
                                    &assumptions,
                                    &mut ctx,
                                    None,
                                    &taken_core,
                                    &cur_ovs,
                                    loop_scope,
                                    ancestors,
                                    slots,
                                    ret_sites,
                                    &mut cur_prs,
                                    self.m3.is_some().then_some((&mut term_pub_range_ops, true)),
                                    ymm_state.as_deref(),
                                )?;
                                term_edge_ranges = te_ranges;
                                OwnedTermCert::Jcc {
                                    cond_node,
                                    flag_eq_step,
                                    taken_edge: Some(te),
                                    not_taken_edge: None,
                                }
                            }
                            AbsFlagPub::Const(false) => {
                                let (fe, fe_ranges) = self.resolve_or_explore_edge_secrecy(
                                    fn_name,
                                    num_func_vars,
                                    ret_addr_node,
                                    func_nodes,
                                    regions,
                                    &mut dag,
                                    &assumptions,
                                    &mut ctx,
                                    None,
                                    &not_taken_core,
                                    &cur_ovs,
                                    loop_scope,
                                    ancestors,
                                    slots,
                                    ret_sites,
                                    &mut cur_prs,
                                    self.m3.is_some().then_some((&mut term_pub_range_ops, true)),
                                    ymm_state.as_deref(),
                                )?;
                                term_edge2_ranges = fe_ranges;
                                OwnedTermCert::Jcc {
                                    cond_node,
                                    flag_eq_step,
                                    taken_edge: None,
                                    not_taken_edge: Some(fe),
                                }
                            }
                            AbsFlagPub::Sym(cn) => {
                                let hyp_t = Constraint::FlagEq {
                                    flag_node: cn,
                                    val: true,
                                };
                                let hyp_f = Constraint::FlagEq {
                                    flag_node: cn,
                                    val: false,
                                };
                                let (taken_scope, not_taken_scope, explore_ft_first) = self
                                    .classify_jcc_loop_scopes(
                                        target,
                                        fallthrough,
                                        loop_scope,
                                        ancestors,
                                        slots,
                                    );
                                let has_m3_written_secret_buf = self.m3.is_some()
                                    && regions.iter().enumerate().any(|(ridx, reg)| {
                                        matches!(reg.kind, RegionKind::BufferRw)
                                            && !reg.is_dma
                                            && matches!(
                                                reg.default_class,
                                                RegionDefault::Secret
                                                    | RegionDefault::StridedSecretRanges { .. }
                                            )
                                            && (self
                                                .current_fn_written_sym_regions
                                                .get(ridx)
                                                .copied()
                                                .unwrap_or(false)
                                                || self
                                                    .current_fn_written_offs
                                                    .iter()
                                                    .any(|&(rr, _)| rr == ridx as u8))
                                    });
                                let prejoin_res = if self.m2.is_some()
                                    && ymm_state.is_none()
                                    && (self.m3.is_none()
                                        || (cur_prs.is_empty() && !has_m3_written_secret_buf))
                                    && taken_scope == loop_scope
                                    && not_taken_scope == loop_scope
                                {
                                    self.try_skip_if_prejoin(
                                        fn_name,
                                        num_func_vars,
                                        ret_addr_node,
                                        func_nodes,
                                        regions,
                                        &mut dag,
                                        &assumptions,
                                        &mut ctx,
                                        Some(hyp_t),
                                        Some(hyp_f),
                                        &taken_core,
                                        &not_taken_core,
                                        &cur_ovs,
                                        loop_scope,
                                        ancestors,
                                        slots,
                                        ret_sites,
                                    )?
                                } else {
                                    None
                                };
                                let explore_ft_first = if let Some(ps) = &self.prejoin_state {
                                    if ps.loop_scope == loop_scope && ps.captured_slot.is_none() {
                                        if target == ps.join_rip {
                                            true
                                        } else if fallthrough == ps.join_rip {
                                            false
                                        } else {
                                            explore_ft_first
                                        }
                                    } else {
                                        explore_ft_first
                                    }
                                } else {
                                    explore_ft_first
                                };
                                let (te, te_ranges, fe, fe_ranges) = if let Some((te, fe)) =
                                    prejoin_res
                                {
                                    (te, Vec::new(), fe, Vec::new())
                                } else if explore_ft_first {
                                    let (mut fe, mut fe_ranges) = self
                                        .resolve_or_explore_edge_with_extra_hyps_ops_secrecy(
                                            fn_name,
                                            num_func_vars,
                                            ret_addr_node,
                                            func_nodes,
                                            regions,
                                            &mut dag,
                                            &assumptions,
                                            &mut ctx,
                                            Some(hyp_f),
                                            &[],
                                            &not_taken_core,
                                            &cur_ovs,
                                            not_taken_scope,
                                            ancestors,
                                            slots,
                                            ret_sites,
                                            &mut cur_prs,
                                            self.m3
                                                .is_some()
                                                .then_some((&mut term_pub_range_ops, true)),
                                            ymm_state.as_deref(),
                                        )?;
                                    let fe_w0 = slots[fe.target_block as usize].widen_patches.len();
                                    let (te, te_ranges) = self
                                        .resolve_or_explore_edge_with_extra_hyps_ops_secrecy(
                                            fn_name,
                                            num_func_vars,
                                            ret_addr_node,
                                            func_nodes,
                                            regions,
                                            &mut dag,
                                            &assumptions,
                                            &mut ctx,
                                            Some(hyp_t),
                                            &[],
                                            &taken_core,
                                            &cur_ovs,
                                            taken_scope,
                                            ancestors,
                                            slots,
                                            ret_sites,
                                            &mut cur_prs,
                                            self.m3
                                                .is_some()
                                                .then_some((&mut term_pub_range_ops, true)),
                                            ymm_state.as_deref(),
                                        )?;
                                    let fe_patches: Vec<DiamondPatch> =
                                        slots[fe.target_block as usize].widen_patches[fe_w0..]
                                            .to_vec();
                                    for p in &fe_patches {
                                        apply_diamond_patch(&mut fe, p);
                                        apply_diamond_patch_secrecy_edges(&mut fe_ranges, p);
                                    }
                                    (te, te_ranges, fe, fe_ranges)
                                } else {
                                    let (mut te, mut te_ranges) = self
                                        .resolve_or_explore_edge_with_extra_hyps_ops_secrecy(
                                            fn_name,
                                            num_func_vars,
                                            ret_addr_node,
                                            func_nodes,
                                            regions,
                                            &mut dag,
                                            &assumptions,
                                            &mut ctx,
                                            Some(hyp_t),
                                            &[],
                                            &taken_core,
                                            &cur_ovs,
                                            taken_scope,
                                            ancestors,
                                            slots,
                                            ret_sites,
                                            &mut cur_prs,
                                            self.m3
                                                .is_some()
                                                .then_some((&mut term_pub_range_ops, true)),
                                            ymm_state.as_deref(),
                                        )?;
                                    let te_w0 = slots[te.target_block as usize].widen_patches.len();
                                    let (fe, fe_ranges) = self
                                        .resolve_or_explore_edge_with_extra_hyps_ops_secrecy(
                                            fn_name,
                                            num_func_vars,
                                            ret_addr_node,
                                            func_nodes,
                                            regions,
                                            &mut dag,
                                            &assumptions,
                                            &mut ctx,
                                            Some(hyp_f),
                                            &[],
                                            &not_taken_core,
                                            &cur_ovs,
                                            not_taken_scope,
                                            ancestors,
                                            slots,
                                            ret_sites,
                                            &mut cur_prs,
                                            self.m3
                                                .is_some()
                                                .then_some((&mut term_pub_range_ops, true)),
                                            ymm_state.as_deref(),
                                        )?;
                                    // Replay join-widenings of `te`'s target applied while exploring `fe`.
                                    let te_patches: Vec<DiamondPatch> =
                                        slots[te.target_block as usize].widen_patches[te_w0..]
                                            .to_vec();
                                    for p in &te_patches {
                                        apply_diamond_patch(&mut te, p);
                                        apply_diamond_patch_secrecy_edges(&mut te_ranges, p);
                                    }
                                    (te, te_ranges, fe, fe_ranges)
                                };
                                term_edge_ranges = te_ranges;
                                term_edge2_ranges = fe_ranges;
                                OwnedTermCert::Jcc {
                                    cond_node,
                                    flag_eq_step,
                                    taken_edge: Some(te),
                                    not_taken_edge: Some(fe),
                                }
                            }
                        },
                    }
                }

                X86Inst::Ret => {
                    if self.m3.is_some() {
                        if cur_prs.len() >= 2 {
                            secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                                &mut dag,
                                &mut ctx,
                                regions,
                                cur_var,
                                &mut cur_prs,
                                &mut term_pub_range_ops,
                            );
                            for (ridx, reg) in regions.iter().enumerate() {
                                if matches!(reg.kind, RegionKind::BufferRw)
                                    && cur_prs
                                        .iter()
                                        .filter(|p| p.region_idx == ridx as u8)
                                        .count()
                                        >= 2
                                {
                                    secrecy_pub_ranges::try_synthesize_b4a_merge_region_symbolic(
                                        &mut dag,
                                        &mut ctx,
                                        regions,
                                        cur_var,
                                        &mut cur_prs,
                                        &mut term_pub_range_ops,
                                        ridx as u8,
                                    );
                                }
                            }
                        }
                        for (ridx, reg) in regions.iter().enumerate() {
                            if matches!(reg.kind, RegionKind::BufferRw)
                                && !reg.is_dma
                                && matches!(
                                    reg.default_class,
                                    RegionDefault::Secret
                                        | RegionDefault::StridedSecretRanges { .. }
                                )
                            {
                                secrecy_pub_ranges::try_synthesize_b4b_promote_written_ovs(
                                    &mut dag,
                                    &mut ctx,
                                    regions,
                                    &cur_ovs,
                                    &mut cur_prs,
                                    &mut term_pub_range_ops,
                                    ridx as u8,
                                    &self.current_fn_written_offs,
                                    self.current_fn_written_sym_regions
                                        .get(ridx)
                                        .copied()
                                        .unwrap_or(false),
                                    &slots[0].entry_overrides,
                                );
                            }
                        }
                        if cur_prs.len() >= 2 {
                            secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                                &mut dag,
                                &mut ctx,
                                regions,
                                cur_var,
                                &mut cur_prs,
                                &mut term_pub_range_ops,
                            );
                            for (ridx, reg) in regions.iter().enumerate() {
                                if matches!(reg.kind, RegionKind::BufferRw)
                                    && cur_prs
                                        .iter()
                                        .filter(|p| p.region_idx == ridx as u8)
                                        .count()
                                        >= 2
                                {
                                    secrecy_pub_ranges::try_synthesize_b4a_merge_region_symbolic(
                                        &mut dag,
                                        &mut ctx,
                                        regions,
                                        cur_var,
                                        &mut cur_prs,
                                        &mut term_pub_range_ops,
                                        ridx as u8,
                                    );
                                }
                            }
                        }
                    }
                    let fallthrough = core.rip.wrapping_add(inst_len as u64);
                    let rsp_raw =
                        raw_word_node_w64(&mut dag, &core.regs, REG_RSP).ok_or_else(|| {
                            format!("{fn_name}: Ret with non-public RSP at 0x{:x}", core.rip)
                        })?;
                    let rsp_hint = PubOpHint {
                        node: rsp_raw,
                        eq_step: None,
                    };
                    let ret_addr_mem = MemAddr {
                        base: Some(REG_RSP),
                        index: None,
                        disp: 0,
                        rip_rel: false,
                    };
                    let ret_mem = ctx
                        .prove_mem_access(
                            &mut dag,
                            regions,
                            self.rdata_base,
                            self.rdata,
                            &core.regs,
                            ret_addr_mem,
                            fallthrough,
                            Width::W64,
                            true,
                        )
                        .ok_or_else(|| format!("{fn_name}: Ret [rsp] OOB at 0x{:x}", core.rip))?;
                    let aw_ret = if matches!(
                        regions[ret_mem.region_idx as usize].kind,
                        RegionKind::StackRetAddr { .. }
                    ) {
                        abs_word_from_node(ret_addr_node)
                    } else {
                        read_mem_local(
                            &dag,
                            regions,
                            self.rdata_base,
                            self.rdata,
                            &cur_ovs,
                            Width::W64,
                            &ret_mem,
                        )
                    };
                    let popped_hint = ctx
                        .prove_word_pub_masked(&mut dag, &aw_ret, Width::W64)
                        .ok_or_else(|| {
                            format!("{fn_name}: Ret popped non-public RIP at 0x{:x}", core.rip)
                        })?;
                    let popped_node = popped_hint.node;
                    let popped_eq = popped_hint.eq_step;
                    let eq_to_ret = if popped_node == ret_addr_node {
                        None
                    } else {
                        Some(
                            ctx.prove_eq(&mut dag, popped_node, ret_addr_node)
                                .ok_or_else(|| {
                                    format!(
                                        "{fn_name}: Ret popped RIP != ret_addr_node at 0x{:x}",
                                        core.rip
                                    )
                                })?,
                        )
                    };
                    let ret_val_eq_step = ctx.chain_eq(&dag, popped_eq, eq_to_ret);

                    let new_rsp_raw_node = dag.addr_offset(rsp_raw, 8);
                    let (new_rsp_node, new_rsp_eq_step) =
                        ctx.normalize_node(&mut dag, new_rsp_raw_node);

                    let mut post_ret_regs = core.regs;
                    write_reg_local(
                        &mut post_ret_regs,
                        REG_RSP,
                        Width::W64,
                        true,
                        abs_word_from_node(new_rsp_node),
                    );

                    // Remove any stale RetSite for `b_idx` if `b_idx` was re-explored!
                    ret_sites.retain(|r| r.block_idx != b_idx);
                    ret_sites.push(RetSite {
                        block_idx: b_idx,
                        dag: dag.clone(),
                        ctx: ctx.clone(),
                        post_ret_regs,
                        post_ret_flags: core.flags,
                        post_ret_ovs: cur_ovs,
                        post_ret_pub_ranges: cur_prs.clone(),
                        rsp_hint,
                        ret_mem,
                        ret_val_eq_step,
                        new_rsp_raw_node,
                        new_rsp_node,
                        new_rsp_eq_step,
                    });

                    // Placeholder `Ret` (finalized once all `RetSite`s of `func` are collected).
                    OwnedTermCert::Ret(Box::new(OwnedRetCert {
                        use_alt_exit: false,
                        rsp_hint,
                        ret_mem,
                        ret_val_eq_step,
                        new_rsp_raw_node,
                        new_rsp_node,
                        new_rsp_eq_step,
                        exit_extra_var_subst: Vec::new(),
                        exit_extra_node_map: Vec::new(),
                        exit_postcond_proofs: Vec::new(),
                        exit_reg_eq_steps: [None; 128],
                        exit_flag_eq_steps: [None; 8],
                        exit_ov_eq_steps: Vec::new(),
                    }))
                }

                X86Inst::RepMovs { width } | X86Inst::RepStos { width } => {
                    let is_movs = matches!(inst, X86Inst::RepMovs { .. });
                    if self.m3.is_some() {
                        let mut need_b4a = false;
                        if is_movs {
                            let src_addr = MemAddr {
                                base: Some(REG_RSI),
                                index: None,
                                disp: 0,
                                rip_rel: false,
                            };
                            let saved_n = dag.nodes.len();
                            let saved_s = ctx.steps.len();
                            let fallthrough = core.rip.wrapping_add(inst_len as u64);
                            let sm_probe = ctx.prove_mem_access(
                                &mut dag,
                                regions,
                                self.rdata_base,
                                self.rdata,
                                &core.regs,
                                src_addr,
                                fallthrough,
                                width,
                                true,
                            );
                            if let Some(sm) = sm_probe {
                                let s_reg = regions[sm.region_idx as usize];
                                if !s_reg.is_dma
                                    && matches!(
                                        s_reg.default_class,
                                        RegionDefault::Secret
                                            | RegionDefault::StridedSecretRanges { .. }
                                    )
                                {
                                    let has_pub_at_src = match sm.const_off {
                                        Some(c_off) => cur_ovs.iter().any(|ov| {
                                            ov.region_idx == sm.region_idx
                                                && ov.off == c_off
                                                && matches!(
                                                    ov.val,
                                                    AbsByte::Const(_) | AbsByte::PubExpr { .. }
                                                )
                                        }),
                                        None => true,
                                    };
                                    let b4b_promoted = if has_pub_at_src {
                                        secrecy_pub_ranges::try_synthesize_b4b_promote_ovs(
                                            &mut dag,
                                            &mut ctx,
                                            regions,
                                            &cur_ovs,
                                            &mut cur_prs,
                                            &mut term_pub_range_ops,
                                            sm.region_idx,
                                            sm.const_off.map(|o| o as u64),
                                            None,
                                        )
                                    } else {
                                        false
                                    };
                                    let src_has_pr_near_sm = match sm.const_off {
                                        Some(c_off) => {
                                            let c_off64 = c_off as u64;
                                            cur_prs.iter().any(|p| {
                                                p.region_idx == sm.region_idx
                                                    && match (
                                                        dag.const_of(p.off_node),
                                                        dag.const_of(p.len_node),
                                                    ) {
                                                        (Some(po), Some(pl)) => {
                                                            po <= c_off64
                                                                && c_off64 < po.saturating_add(pl)
                                                        }
                                                        (Some(po), None) => po <= c_off64,
                                                        _ => true,
                                                    }
                                            })
                                        }
                                        None => true,
                                    };
                                    need_b4a = b4b_promoted || src_has_pr_near_sm;
                                    if need_b4a
                                        && matches!(s_reg.kind, RegionKind::StackFrame)
                                        && cur_prs
                                            .iter()
                                            .filter(|p| p.region_idx == sm.region_idx)
                                            .count()
                                            >= 2
                                    {
                                        secrecy_pub_ranges::try_synthesize_b4a_merge_region_symbolic(
                                            &mut dag,
                                            &mut ctx,
                                            regions,
                                            cur_var,
                                            &mut cur_prs,
                                            &mut term_pub_range_ops,
                                            sm.region_idx,
                                        );
                                    }
                                }
                            } else {
                                ctx.rollback_to(&mut dag, saved_s, saved_n);
                            }
                        }
                        if need_b4a && cur_prs.len() >= 2 {
                            secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                                &mut dag,
                                &mut ctx,
                                regions,
                                cur_var,
                                &mut cur_prs,
                                &mut term_pub_range_ops,
                            );
                        }
                    }
                    let (rep_cert, done_ranges, loop_ranges, rep_prl, rep_prw, rep_sc) = self
                        .build_rep_term_secrecy(
                            fn_name,
                            num_func_vars,
                            ret_addr_node,
                            func_nodes,
                            regions,
                            b_idx,
                            &mut dag,
                            &mut block_fresh_vars,
                            &assumptions,
                            &mut ctx,
                            &core,
                            &cur_ovs,
                            &cur_prs,
                            is_movs,
                            width,
                            inst_len,
                            loop_scope,
                            ancestors,
                            slots,
                            ret_sites,
                            ymm_state.as_deref(),
                        )?;
                    term_edge_ranges = done_ranges;
                    term_edge2_ranges = loop_ranges;
                    term_pub_range_load = rep_prl;
                    term_pub_range_write = rep_prw;
                    term_rep_strided_copy = rep_sc;
                    OwnedTermCert::Rep(Box::new(rep_cert))
                }

                X86Inst::Call { target } => {
                    let (call_cert, m3_cc_opt) = self.build_call_term_secrecy(
                        fn_name,
                        num_func_vars,
                        ret_addr_node,
                        func_nodes,
                        regions,
                        &mut dag,
                        &mut block_fresh_vars,
                        &assumptions,
                        &mut ctx,
                        &core,
                        &cur_ovs,
                        target,
                        inst_len,
                        loop_scope,
                        ancestors,
                        slots,
                        ret_sites,
                        std::mem::take(&mut cur_releases),
                        cur_var,
                        &mut cur_prs,
                        &mut term_pub_range_ops,
                    )?;
                    term_call_cert = m3_cc_opt;
                    OwnedTermCert::Call(Box::new(call_cert))
                }

                X86Inst::Hlt => {
                    if self.m3.is_some() && !cur_prs.is_empty() {
                        return Err(format!(
                            "{fn_name}: Hlt reached with {} active M3 pub_ranges at 0x{:x}",
                            cur_prs.len(),
                            core.rip
                        ));
                    }
                    let cur_ovs = ov_buf[..ov_len].to_vec();
                    let mut stay_edge = if inst_hints.is_empty() {
                        // Exact identity self-edge back to this 0-hint `hlt` block!
                        let var_subst: Vec<u16> = (0..num_entry_vars).map(|v| dag.var(v)).collect();
                        let node_map: Vec<u16> = (0..slots[b_idx].entry_node_len).collect();
                        let mut edge_hyps = Vec::new();
                        let mut edge_hyp_sources = Vec::new();
                        let mut edge_steps = Vec::new();
                        let mut assumption_proofs =
                            Vec::with_capacity(num_entry_assumptions as usize);
                        for ai in 0..(num_entry_assumptions as usize) {
                            let c = assumptions[ai];
                            let src_step = prove_constraint_in_ctx(&mut dag, &mut ctx, c)
                                .ok_or_else(|| {
                                    format!("{fn_name}: Hlt stay_edge assumption {ai} failed")
                                })?;
                            let h_idx = edge_hyps.len() as u16;
                            edge_hyps.push(c);
                            edge_hyp_sources.push(Some(src_step));
                            edge_steps.push(VerifiedStep {
                                rule: ProofRule::Premise { idx: h_idx },
                                out: c,
                            });
                            assumption_proofs.push(h_idx);
                        }
                        OwnedEdgeCert {
                            target_block: b_idx as u16,
                            var_subst,
                            node_map,
                            edge_hyps,
                            edge_hyp_sources,
                            edge_steps,
                            assumption_proofs,
                            reg_eq_steps: [None; 128],
                            flag_eq_steps: [None; 8],
                            ov_eq_steps: vec![None; slots[b_idx].entry_overrides.len()],
                        }
                    } else {
                        self.resolve_or_explore_edge(
                            fn_name,
                            num_func_vars,
                            ret_addr_node,
                            func_nodes,
                            regions,
                            &mut dag,
                            &assumptions,
                            &mut ctx,
                            None,
                            &core,
                            &cur_ovs,
                            loop_scope,
                            ancestors,
                            slots,
                            ret_sites,
                            None,
                        )?
                    };

                    let stay_w0 = slots[stay_edge.target_block as usize].widen_patches.len();

                    let irq = match core.flags.if_flag {
                        AbsFlag::Const(false) => None,
                        AbsFlag::Const(true) => {
                            let m2 = self.m2.clone().ok_or_else(|| {
                                format!(
                                    "{fn_name}: Hlt with IF=true outside M2 mode at 0x{:x}",
                                    core.rip
                                )
                            })?;
                            let aw_rsp = read_reg_local(&core.regs, REG_RSP, Width::W64, true);
                            let rsp_hint = ctx
                                .prove_word_pub_masked(&mut dag, &aw_rsp, Width::W64)
                                .ok_or_else(|| {
                                    format!("{fn_name}: Hlt RSP not public at 0x{:x}", core.rip)
                                })?;
                            let (s_hr, sp_off_opt, _) =
                                classify_caller_ptr(&mut dag, &mut ctx, regions, rsp_hint.node)
                                    .ok_or_else(|| {
                                        format!(
                                            "{fn_name}: Hlt RSP not in stack region at 0x{:x}",
                                            core.rip
                                        )
                                    })?;
                            let sp_off = sp_off_opt.ok_or_else(|| {
                                format!("{fn_name}: Hlt RSP dynamic offset at 0x{:x}", core.rip)
                            })?;
                            if s_hr != 0 || (sp_off as u64) < (m2.isr_scratch_bytes as u64) + 55u64
                            {
                                return Err(format!(
                                    "{fn_name}: Hlt stack headroom too small (hr={s_hr}, sp_off={sp_off}) at 0x{:x}",
                                    core.rip
                                ));
                            }
                            let sb_node = regions[0].base_node;
                            let sp_off_raw_node = dag.addr_offset(sb_node, sp_off as u64);
                            let sp_off_eq_step = if sp_off_raw_node == rsp_hint.node {
                                None
                            } else {
                                Some(
                                    ctx.prove_eq(&mut dag, sp_off_raw_node, rsp_hint.node)
                                        .ok_or_else(|| {
                                            format!(
                                                "{fn_name}: Hlt RSP offset eq failed at 0x{:x}",
                                                core.rip
                                            )
                                        })?,
                                )
                            };
                            let sp_bound_const_node = dag.const_u64(sp_off as u64);
                            let sp_bound_ule_step = match dag.nodes[regions[0].len_node as usize] {
                                SymNode::Const(cl) if (sp_off as u64) < cl => None,
                                _ => Some(
                                    ctx.prove_ult(
                                        &mut dag,
                                        sp_bound_const_node,
                                        regions[0].len_node,
                                    )
                                    .ok_or_else(|| {
                                        format!("{fn_name}: Hlt sp_off < stack_len failed")
                                    })?,
                                ),
                            };
                            let no_wrap_step = if sp_off_raw_node == rsp_hint.node {
                                None
                            } else {
                                prove_constraint_in_ctx(
                                    &mut dag,
                                    &mut ctx,
                                    Constraint::NoOverflowAdd {
                                        a: sb_node,
                                        b: sp_bound_const_node,
                                    },
                                )
                            };
                            // Mirror `check_hlt_cert` in `crates/x86-ct/src/cert.rs`:
                            // 1) wipe stack overrides in `[0, sp_off)` (clobbered by IRQ + ISR),
                            // 2) canonicalize `RSP` bytes to `PubExpr { node: rsp_hint.node }`,
                            // 3) havoc arithmetic flags `{cf, pf, af, zf, sf, of}` to `Secret`
                            //    while preserving `df = false`, `if_flag = true`.
                            let mut resume_core = core;
                            resume_core.rip = core.rip.wrapping_add(inst_len as u64);
                            for bk in 0..8usize {
                                resume_core.regs[32 + bk] = AbsByte::PubExpr {
                                    node: rsp_hint.node,
                                    byte_idx: bk as u8,
                                };
                            }
                            resume_core.flags.cf = AbsFlag::Secret;
                            resume_core.flags.pf = AbsFlag::Secret;
                            resume_core.flags.af = AbsFlag::Secret;
                            resume_core.flags.zf = AbsFlag::Secret;
                            resume_core.flags.sf = AbsFlag::Secret;
                            resume_core.flags.of = AbsFlag::Secret;
                            resume_core.flags.df = AbsFlag::Const(false);
                            resume_core.flags.if_flag = AbsFlag::Const(true);
                            let mut resume_ovs = cur_ovs;
                            resume_ovs.retain(|ov| !(ov.region_idx == 0 && ov.off < sp_off));
                            let resume_edge = self.resolve_or_explore_edge(
                                fn_name,
                                num_func_vars,
                                ret_addr_node,
                                func_nodes,
                                regions,
                                &mut dag,
                                &assumptions,
                                &mut ctx,
                                None,
                                &resume_core,
                                &resume_ovs,
                                loop_scope,
                                ancestors,
                                slots,
                                ret_sites,
                                None,
                            )?;
                            Some(OwnedHltIrqCert {
                                isr_idx: m2.isr_postorder_idx as u16,
                                isr_scratch_bytes: m2.isr_scratch_bytes,
                                stack_region_idx: 0,
                                sp_off,
                                rsp_hint,
                                sp_off_raw_node,
                                sp_off_eq_step,
                                sp_bound_const_node,
                                sp_bound_ule_step,
                                no_wrap_step,
                                resume_edge,
                            })
                        }
                        _ => {
                            return Err(format!(
                                "{fn_name}: Hlt with non-constant IF={:?} at 0x{:x}",
                                core.flags.if_flag, core.rip
                            ));
                        }
                    };
                    let stay_patches: Vec<DiamondPatch> =
                        slots[stay_edge.target_block as usize].widen_patches[stay_w0..].to_vec();
                    for p in &stay_patches {
                        apply_diamond_patch(&mut stay_edge, p);
                    }
                    OwnedTermCert::Hlt(Box::new(OwnedHltCert { stay_edge, irq }))
                }

                X86Inst::Ud2 => {
                    let uc = find_contradiction_cert(&dag.nodes, &ctx.steps).ok_or_else(|| {
                        format!("{fn_name}: reachable ud2 trap at 0x{:x}", core.rip)
                    })?;
                    OwnedTermCert::Ud2Unreachable(uc)
                }

                _ => unreachable!(),
            };

            slots[b_idx].explored = true;
            let m3_blk = self.m3.is_some().then(|| OwnedBlockReleaseCert {
                entry_pub_ranges: slots[b_idx].entry_pub_ranges.clone(),
                entry_untouched_regions: 0,
                inst_certs: m3_inst_certs,
                term_releases: cur_releases,
                term_pub_range_load,
                term_pub_range_write,
                term_rep_strided_copy,
                term_pub_range_ops,
                edge_ranges: term_edge_ranges,
                edge2_ranges: term_edge2_ranges,
                call_cert: term_call_cert,
                exit_ranges: Vec::new(),
            });
            slots[b_idx].final_block = Some(crate::explorer::OwnedCertifiedBlock::new(
                OwnedBlockCert {
                    num_vars: dag.num_vars,
                    num_entry_vars,
                    num_entry_assumptions,
                    fresh_vars: block_fresh_vars,
                    entry_node_len: slots[b_idx].entry_node_len,
                    nodes: dag.nodes,
                    assumptions,
                    entry_core: slots[b_idx].entry_core,
                    entry_overrides: slots[b_idx].entry_overrides.clone(),
                    steps: ctx.steps,
                    inst_hints,
                    term,
                },
                m3_blk,
            ));
            return Ok(());
        }
    }
}
