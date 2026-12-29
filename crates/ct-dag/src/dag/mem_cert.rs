//! Memory access certification, sub-range inference, and symbolic offset peeling.

use super::{ProofCtx, SymDag, raw_word_node_w64};
use uws_x86_ct::isa::model::{AluOp, MemAddr, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlagPub, Constraint, MemRegionSpec, ProofRule, RegionDefault, RegionKind, SymNode,
};
use uws_x86_ct::symbolic::step::{
    MemAccessCert, MemStrideSlotCert, MemSubRangeCert, check_mem_access_in_bounds,
    check_mem_addr_is_node,
};

impl ProofCtx {
    /// Build a validated `MemAccessCert` for `addr` at access width `w`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_mem_access(
        &mut self,
        dag: &mut SymDag,
        regions: &[MemRegionSpec],
        rdata_base: u64,
        rdata: &[u8],
        regs: &[AbsByte; 128],
        addr: MemAddr,
        fallthrough: u64,
        w: Width,
        is_load: bool,
    ) -> Option<MemAccessCert> {
        let disp_u64 = addr.disp as u64;
        let (base_node, index_node, raw_candidates) = if addr.rip_rel {
            let target_ea = fallthrough.wrapping_add(disp_u64);
            let raw_n = dag.const_u64(target_ea);
            (None, None, vec![raw_n])
        } else {
            let bn = match addr.base {
                Some(b_reg) => Some(raw_word_node_w64(dag, regs, b_reg)?),
                None => None,
            };
            let (ixn, sc_val) = match addr.index {
                Some((ix_reg, sc)) => (Some(raw_word_node_w64(dag, regs, ix_reg)?), sc),
                None => (None, 1u8),
            };
            let mut raws = Vec::new();
            if ixn.is_none() && disp_u64 == 0 {
                if let Some(b) = bn {
                    raws.push(b);
                }
            }
            let av = dag.addr_val(bn, ixn, sc_val, disp_u64, u64::MAX);
            if !raws.contains(&av) {
                raws.push(av);
            }
            (bn, ixn, raws)
        };

        fn addr_mentions_base(dag: &SymDag, n: u16, target: u16, depth: u8) -> bool {
            if n == target {
                return true;
            }
            if depth == 0 {
                return false;
            }
            match dag.nodes.get(n as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a,
                    b,
                    cf_in: AbsFlagPub::Const(false),
                }) => {
                    addr_mentions_base(dag, a, target, depth - 1)
                        || addr_mentions_base(dag, b, target, depth - 1)
                }
                Some(SymNode::AddrVal {
                    base,
                    index,
                    scale,
                    mask: u64::MAX,
                    ..
                }) => {
                    base.is_some_and(|b| addr_mentions_base(dag, b, target, depth - 1))
                        || (scale == 1
                            && index
                                .is_some_and(|ix| addr_mentions_base(dag, ix, target, depth - 1)))
                }
                _ => false,
            }
        }

        for raw_n in raw_candidates {
            let (canon_addr, addr_eq_step) = self.normalize_node(dag, raw_n);
            let (addr_root, addr_disp) = dag.as_base_plus_disp(canon_addr);
            let addr_is_ground = dag.eval_ground_u64(canon_addr).is_some();
            let mut ordered_regions: Vec<usize> = Vec::with_capacity(regions.len());
            for pass in 0..3 {
                for (r_idx, reg_spec) in regions.iter().enumerate() {
                    if !is_load
                        && !matches!(reg_spec.kind, RegionKind::StackFrame | RegionKind::BufferRw)
                    {
                        continue;
                    }
                    let (reg_root, _) = dag.as_base_plus_disp(reg_spec.base_node);
                    let reg_is_const = dag.const_of(reg_spec.base_node).is_some();
                    let likely = reg_root == addr_root
                        || addr_mentions_base(dag, canon_addr, reg_spec.base_node, 3)
                        || addr_mentions_base(dag, canon_addr, reg_root, 3)
                        || (reg_is_const
                            && (addr_is_ground
                                || (addr_disp >= rdata_base
                                    && addr_disp < rdata_base.saturating_add(rdata.len() as u64))));
                    let bucket = if likely {
                        0
                    } else if !reg_is_const {
                        1
                    } else {
                        2
                    };
                    if pass == bucket {
                        ordered_regions.push(r_idx);
                    }
                }
            }
            for r_idx in ordered_regions {
                let saved_nodes = dag.nodes.len();
                let saved_steps = self.steps.len();
                if let Some(mc) = self.try_build_mem_cert_for_region(
                    dag,
                    regions,
                    rdata_base,
                    rdata,
                    regs,
                    addr,
                    fallthrough,
                    w,
                    is_load,
                    base_node,
                    index_node,
                    raw_n,
                    canon_addr,
                    addr_eq_step,
                    r_idx as u8,
                ) {
                    return Some(mc);
                }
                self.rollback_to(dag, saved_steps, saved_nodes);
            }
        }
        None
    }
    #[allow(clippy::too_many_arguments)]
    fn try_build_mem_cert_for_region(
        &mut self,
        dag: &mut SymDag,
        regions: &[MemRegionSpec],
        rdata_base: u64,
        rdata: &[u8],
        regs: &[AbsByte; 128],
        addr: MemAddr,
        fallthrough: u64,
        w: Width,
        is_load: bool,
        base_node: Option<u16>,
        index_node: Option<u16>,
        raw_addr_node: u16,
        canon_addr: u16,
        addr_eq_step: Option<u16>,
        r_idx: u8,
    ) -> Option<MemAccessCert> {
        let reg_spec = regions[r_idx as usize];
        let wb = w.byte_len() as u64;
        let wb_n = dag.const_u64(wb);

        // 1. Constant `u32` offset inside `reg_spec`
        let const_off_cand: Option<u32> = match (
            dag.eval_ground_u64(canon_addr),
            dag.eval_ground_u64(reg_spec.base_node),
        ) {
            (Some(va), Some(vb)) if va >= vb => u32::try_from(va - vb).ok(),
            _ => {
                let (ra, da) = dag.as_base_plus_disp(canon_addr);
                let (rb, db) = dag.as_base_plus_disp(reg_spec.base_node);
                if ra == rb {
                    u32::try_from(da.wrapping_sub(db)).ok()
                } else {
                    None
                }
            }
        };

        if let Some(c_off) = const_off_cand {
            let off_u64 = c_off as u64;
            let off_node = dag.const_u64(off_u64);
            let off_add_node = if c_off == 0 {
                reg_spec.base_node
            } else {
                dag.addr_offset(reg_spec.base_node, off_u64)
            };
            // `check_mem_access_in_bounds` checks `check_step_proves_eq(steps, mc.off_eq_step, mc.addr_node, mc.off_add_node)`!
            if let Some(off_eq_raw) = self.prove_eq(dag, canon_addr, off_add_node) {
                let off_eq_step = if canon_addr == off_add_node {
                    None
                } else {
                    Some(off_eq_raw)
                };
                let wb_add_node = dag.const_u64(off_u64 + wb);
                let bound_step = if dag.const_of(reg_spec.len_node).is_some() {
                    None
                } else {
                    self.prove_ule(dag, wb_add_node, reg_spec.len_node)
                };
                let load_pub_node = if is_load && matches!(reg_spec.kind, RegionKind::PublicRo) {
                    Some(dag.load_pub(canon_addr, w))
                } else {
                    None
                };
                let mc = MemAccessCert {
                    base_node,
                    index_node,
                    raw_addr_node,
                    addr_node: canon_addr,
                    addr_eq_step,
                    region_idx: r_idx,
                    const_off: Some(c_off),
                    off_node,
                    off_add_node,
                    off_eq_step,
                    wb_add_node,
                    no_ovf_step: None,
                    bound_step,
                    load_pub_node,
                    sub_range: None,
                    stride_slot: None,
                    inv_val_cert: None,
                };
                if check_mem_addr_is_node(
                    &dag.nodes,
                    dag.num_vars,
                    &self.steps,
                    regs,
                    addr,
                    fallthrough,
                    &mc,
                ) && check_mem_access_in_bounds(
                    &dag.nodes,
                    dag.num_vars,
                    regions,
                    rdata_base,
                    rdata,
                    &self.steps,
                    w,
                    &mc,
                ) {
                    return Some(mc);
                }
            }
        }

        // 2. Dynamic offset `off_node` (`const_off: None`)
        let mut sym_off_candidates =
            self.extract_symbolic_offsets(dag, canon_addr, reg_spec.base_node);
        // Preserve un-flattened `raw_addr_node` index terms when a constant sub-base inside
        // `reg_spec` (e.g. `CONTENT_BLOB` inside `ImageRdata`) is indexed by a bounded 64-bit
        // expression `ix` (`Ule(ix, limit)`), because flattening `const_base + (a + disp)` into
        // `a + (const_base + disp)` loses the wrap-free bound on `ix = a + disp`.
        if let Some(cb) = dag.const_of(reg_spec.base_node) {
            if let Some(SymNode::AddrVal {
                base: Some(rb_raw),
                index: Some(ix_raw),
                scale: 1,
                disp: d_raw,
                mask: u64::MAX,
            }) = dag.nodes.get(raw_addr_node as usize).copied()
            {
                let pair_opt = if let Some(ca) = dag.const_of(rb_raw) {
                    Some((ca, ix_raw))
                } else if let Some(ca) = dag.const_of(ix_raw) {
                    Some((ca, rb_raw))
                } else {
                    None
                };
                if let Some((ca, dyn_ix)) = pair_opt {
                    let eff_base = ca.wrapping_add(d_raw);
                    if eff_base >= cb && (eff_base - cb) < (1u64 << 32) {
                        let d_off = eff_base - cb;
                        let (norm_ix, _) = self.normalize_node(dag, dyn_ix);
                        let mut ix_forms = Vec::with_capacity(2);
                        ix_forms.push(norm_ix);
                        if dyn_ix != norm_ix {
                            ix_forms.push(dyn_ix);
                        }
                        for ix_f in ix_forms {
                            let cand = if d_off == 0 {
                                ix_f
                            } else {
                                let d_n = dag.const_u64(d_off);
                                dag.alu_val(Width::W64, AluOp::Add, ix_f, d_n)
                            };
                            if !sym_off_candidates.contains(&cand) {
                                sym_off_candidates.push(cand);
                            }
                        }
                    }
                }
            }
        } else if let Some(SymNode::AddrVal {
            base: Some(rb_raw),
            index: Some(ix_raw),
            scale: 1,
            disp: d_raw,
            mask: u64::MAX,
        }) = dag.nodes.get(raw_addr_node as usize).copied()
        {
            // Also preserve un-flattened `raw_addr_node` index expressions for symbolic bases
            // (e.g. `(%r12, %r8, 1)` where `%r8 = (rcx + ids_len) + 6` was checked directly as
            // `r8 + 2 <= r13` before `normalize_node` reassociated `%r8` into `rcx + (ids_len + 6)`).
            let raw_dyn_ix = if rb_raw == reg_spec.base_node {
                Some(ix_raw)
            } else if ix_raw == reg_spec.base_node {
                Some(rb_raw)
            } else {
                None
            };
            if let Some(dyn_ix) = raw_dyn_ix {
                if d_raw == 0 {
                    if !sym_off_candidates.contains(&dyn_ix) {
                        sym_off_candidates.push(dyn_ix);
                    }
                } else if d_raw < (1u64 << 32) {
                    let cand_addr = dag.addr_offset(dyn_ix, d_raw);
                    if !sym_off_candidates.contains(&cand_addr) {
                        sym_off_candidates.push(cand_addr);
                    }
                    let d_n = dag.const_u64(d_raw);
                    let cand_alu = dag.alu_val(Width::W64, AluOp::Add, dyn_ix, d_n);
                    if !sym_off_candidates.contains(&cand_alu) {
                        sym_off_candidates.push(cand_alu);
                    }
                } else {
                    let neg_d = 0u64.wrapping_sub(d_raw);
                    if neg_d > 0 && neg_d < 65536 {
                        let cand_addr = dag.addr_offset(dyn_ix, d_raw);
                        if !sym_off_candidates.contains(&cand_addr) {
                            sym_off_candidates.push(cand_addr);
                        }
                        if let Some(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: px,
                            b: py,
                            cf_in: AbsFlagPub::Const(false),
                        }) = dag.nodes.get(dyn_ix as usize).copied()
                        {
                            for (keep, adj) in [(px, py), (py, px)] {
                                let new_adj = if let Some(c) = dag.const_of(adj) {
                                    if c >= neg_d && c < (1u64 << 32) {
                                        Some(dag.const_u64(c - neg_d))
                                    } else {
                                        None
                                    }
                                } else if let Some(SymNode::AddrVal {
                                    base: Some(ab),
                                    index: None,
                                    scale: 1,
                                    disp: ad,
                                    mask: u64::MAX,
                                }) = dag.nodes.get(adj as usize).copied()
                                {
                                    if ad >= neg_d && ad < (1u64 << 32) {
                                        Some(if ad == neg_d {
                                            ab
                                        } else {
                                            dag.addr_offset(ab, ad - neg_d)
                                        })
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                };
                                if let Some(na) = new_adj {
                                    let cand_shifted = if dag.const_of(na) == Some(0) {
                                        keep
                                    } else {
                                        dag.alu_val(Width::W64, AluOp::Add, keep, na)
                                    };
                                    if !sym_off_candidates.contains(&cand_shifted) {
                                        sym_off_candidates.push(cand_shifted);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let load_pub_node =
            if is_load && matches!(reg_spec.kind, RegionKind::PublicRo | RegionKind::ImageRdata) {
                Some(dag.load_pub(canon_addr, w))
            } else {
                None
            };

        for off_node in sym_off_candidates {
            let off_add_alu = dag.alu_val(Width::W64, AluOp::Add, reg_spec.base_node, off_node);
            let off_add_addr =
                dag.addr_val(Some(reg_spec.base_node), Some(off_node), 1, 0, u64::MAX);

            for off_add_node in [off_add_addr, off_add_alu] {
                let Some(eq_s) = self
                    .prove_eq(dag, canon_addr, off_add_node)
                    .or_else(|| {
                        if off_add_node != off_add_alu {
                            return None;
                        }
                        let SymNode::AddrVal {
                            base: Some(b0),
                            index: Some(ix0),
                            scale: sc0,
                            disp: d0,
                            mask: u64::MAX,
                        } = dag.nodes.get(canon_addr as usize).copied()?
                        else {
                            return None;
                        };
                        let scaled = dag.addr_val(None, Some(ix0), sc0, d0, u64::MAX);
                        let b0_plus_scaled = dag.alu_val(Width::W64, AluOp::Add, b0, scaled);
                        let eq_split = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: canon_addr,
                                b: b0_plus_scaled,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        )?;
                        let eq_rest = self.prove_eq(dag, b0_plus_scaled, off_add_node)?;
                        self.chain_eq(dag, Some(eq_split), Some(eq_rest))
                    })
                    .or_else(|| {
                        if raw_addr_node == canon_addr {
                            return None;
                        }
                        let eq_raw_off =
                            self.prove_eq(dag, raw_addr_node, off_add_node)
                                .or_else(|| {
                                    // Bridge `AddrVal(base, raw_ix, d_raw)` to `AddrVal(base, off_node, 0)`
                                    // via `AddrVal(base, AddrVal(raw_ix, d_raw), 0)` + `Congruence` when
                                    // `normalize_node(raw_ix)` exposed an unbounded subterm.
                                    let SymNode::AddrVal {
                                        base: Some(rb),
                                        index: Some(rix),
                                        scale: 1,
                                        disp: rd,
                                        mask: u64::MAX,
                                    } = dag.nodes.get(raw_addr_node as usize).copied()?
                                    else {
                                        return None;
                                    };
                                    if rb != reg_spec.base_node
                                        || rd == 0
                                        || off_add_node != off_add_addr
                                    {
                                        return None;
                                    }
                                    let raw_off = dag.addr_offset(rix, rd);
                                    let mid = dag.addr_val(Some(rb), Some(raw_off), 1, 0, u64::MAX);
                                    let eq_mid_raw = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: mid,
                                            b: raw_addr_node,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )?;
                                    let eq_raw_mid = self.emit_eq_sym(dag, eq_mid_raw)?;
                                    let eq_off = self.prove_eq(dag, raw_off, off_node)?;
                                    let eq_b = self.emit_eq_refl(dag, rb);
                                    let eq_mid_off = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: mid,
                                            b: off_add_addr,
                                        },
                                        ProofRule::Congruence {
                                            eq1: Some(eq_b),
                                            eq2: Some(eq_off),
                                            eq3: None,
                                            feq: None,
                                        },
                                    )?;
                                    self.chain_eq(dag, Some(eq_raw_mid), Some(eq_mid_off))
                                })?;
                        let eq_canon_raw = self.emit_eq_sym(dag, addr_eq_step?)?;
                        self.chain_eq(dag, Some(eq_canon_raw), Some(eq_raw_off))
                    })
                else {
                    continue;
                };
                let off_eq_step = if canon_addr == off_add_node {
                    None
                } else {
                    Some(eq_s)
                };
                // 1-byte fast path: `Ult { off_node, reg.len_node }`
                if wb == 1 {
                    if let Some(ult_s) = self.prove_ult(dag, off_node, reg_spec.len_node) {
                        let wb_add_node = dag.alu_val(Width::W64, AluOp::Add, off_node, wb_n);
                        let sub_range = if (!is_load
                            && uws_x86_ct::symbolic::domain::region_uses_overrides_exec(
                                reg_spec.kind,
                            ))
                            || matches!(
                                reg_spec.default_class,
                                RegionDefault::StridedSecretRanges { .. }
                            ) {
                            self.try_infer_mem_sub_range(
                                dag,
                                off_node,
                                wb_add_node,
                                1,
                                reg_spec.len_node,
                                None,
                            )
                        } else {
                            None
                        };
                        let stride_slot =
                            self.try_infer_mem_stride_slot(dag, reg_spec, off_node, 1);
                        let mc = MemAccessCert {
                            base_node,
                            index_node,
                            raw_addr_node,
                            addr_node: canon_addr,
                            addr_eq_step,
                            region_idx: r_idx,
                            const_off: None,
                            off_node,
                            off_add_node,
                            off_eq_step,
                            wb_add_node,
                            no_ovf_step: None,
                            bound_step: Some(ult_s),
                            load_pub_node,
                            sub_range,
                            stride_slot,
                            inv_val_cert: None,
                        };
                        if check_mem_addr_is_node(
                            &dag.nodes,
                            dag.num_vars,
                            &self.steps,
                            regs,
                            addr,
                            fallthrough,
                            &mc,
                        ) && check_mem_access_in_bounds(
                            &dag.nodes,
                            dag.num_vars,
                            regions,
                            rdata_base,
                            rdata,
                            &self.steps,
                            w,
                            &mc,
                        ) {
                            return Some(mc);
                        }
                    }
                }
                // General multi-byte dynamic offset: `wb_add_node = AluVal(Add, W64, off_node, Const(wb))`
                let wb_add_node = dag.alu_val(Width::W64, AluOp::Add, off_node, wb_n);
                let bound_step_opt = self
                    .prove_ule(dag, wb_add_node, reg_spec.len_node)
                    .or_else(|| {
                        self.try_prove_ule_reassoc_disp(
                            dag,
                            off_node,
                            wb,
                            wb_add_node,
                            reg_spec.len_node,
                        )
                    })
                    .or_else(|| {
                        // Reassociate `Add(Add(sd, Add(rel, AddrVal(ix, d))), wb)` -> `Add(sd, Add(rel, AddrVal(ix, d + wb)))`
                        // (e.g. `movzwl 0x10(%r8, %rcx, 1)` inside displaced `eth.payload` slice where `rcx + 18 <= ip_len`).
                        if let Some(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: sd_n,
                            b: inner,
                            cf_in: AbsFlagPub::Const(false),
                        }) = dag.nodes.get(off_node as usize).copied()
                        {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: rel,
                                b: ix_d,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(inner as usize).copied()
                            {
                                let (ix_base, d0) = dag.as_base_plus_disp(ix_d);
                                if d0 < (1u64 << 32) {
                                    let ix_dw = dag.addr_offset(ix_base, d0.wrapping_add(wb));
                                    // Warm up leaf `Ule(ix_dw, y)` for every `Ule(rel + y, K)` fact so the
                                    // relational sum tactic can pair `rel + ix_dw <= rel + y <= K`
                                    // (e.g. `parse_dns_a_response @ 0x14000ffd8`: `y = ip_len`).
                                    let ys: Vec<u16> = self
                                        .ule_indices
                                        .iter()
                                        .filter_map(|&i| match self.steps[i as usize].out {
                                            Constraint::Ule { a: s, .. } => {
                                                match dag.nodes.get(s as usize).copied() {
                                                    Some(SymNode::AluVal {
                                                        bin_op: AluOp::Add,
                                                        w: Width::W64,
                                                        a: sa,
                                                        b: sb,
                                                        cf_in: AbsFlagPub::Const(false),
                                                    }) if sa == rel && sb != ix_d => Some(sb),
                                                    _ => None,
                                                }
                                            }
                                            _ => None,
                                        })
                                        .take(8)
                                        .collect();
                                    for y in ys {
                                        let (s_w, n_w) = (self.steps.len(), dag.nodes.len());
                                        if self.prove_ule(dag, ix_dw, y).is_none() {
                                            self.rollback_to(dag, s_w, n_w);
                                        }
                                    }
                                    let rel_dw = dag.alu_val(Width::W64, AluOp::Add, rel, ix_dw);
                                    let shifted = dag.alu_val(Width::W64, AluOp::Add, sd_n, rel_dw);
                                    if let Some(u_sh) =
                                        self.prove_ule(dag, shifted, reg_spec.len_node)
                                    {
                                        if let Some(eq_sh) =
                                            self.prove_eq(dag, shifted, wb_add_node)
                                        {
                                            return self.try_emit(
                                                dag,
                                                Constraint::Ule {
                                                    a: wb_add_node,
                                                    b: reg_spec.len_node,
                                                },
                                                ProofRule::SubstConstraint {
                                                    c_idx: u_sh,
                                                    eq_idx: eq_sh,
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        None
                    });
                let Some(bound_step) = bound_step_opt else {
                    if std::env::var("M2_DIAG_MEM").ok().is_some_and(|v| {
                        v.parse::<u64>()
                            .map_or(true, |want| dag.const_of(reg_spec.len_node) == Some(want))
                    }) {
                        fn show(dag: &SymDag, n: u16, d: u8) -> String {
                            let nd = dag.nodes[n as usize];
                            if d == 0 {
                                return format!("#{n}");
                            }
                            match nd {
                                SymNode::AluVal { bin_op, a, b, .. } => {
                                    format!(
                                        "#{n}:{bin_op:?}({}, {})",
                                        show(dag, a, d - 1),
                                        show(dag, b, d - 1)
                                    )
                                }
                                SymNode::AddrVal {
                                    base,
                                    index,
                                    scale,
                                    disp,
                                    ..
                                } => format!(
                                    "#{n}:AV({}, {}*{scale}, {})",
                                    base.map_or("-".into(), |x| show(dag, x, d - 1)),
                                    index.map_or("-".into(), |x| show(dag, x, d - 1)),
                                    disp as i64
                                ),
                                _ => format!("#{n}:{nd:?}"),
                            }
                        }
                        eprintln!(
                            "  [DIAG MEM] r={r_idx} off={} len={}",
                            show(dag, off_node, 5),
                            show(dag, reg_spec.len_node, 2)
                        );
                        if let Some(SymNode::AluVal { b: inner, .. }) =
                            dag.nodes.get(off_node as usize).copied()
                        {
                            if let Some(SymNode::AluVal { b: ix_d, .. }) =
                                dag.nodes.get(inner as usize).copied()
                            {
                                let (root, _) = dag.as_base_plus_disp(ix_d);
                                let facts: Vec<String> = self
                                    .steps
                                    .iter()
                                    .filter_map(|st| match st.out {
                                        Constraint::Ule { a, b } | Constraint::Ult { a, b }
                                            if dag.as_base_plus_disp(a).0 == root =>
                                        {
                                            let k = if matches!(st.out, Constraint::Ult { .. }) {
                                                "Ult"
                                            } else {
                                                "Ule"
                                            };
                                            Some(format!(
                                                "{k}({}, {})",
                                                show(dag, a, 2),
                                                show(dag, b, 2)
                                            ))
                                        }
                                        _ => None,
                                    })
                                    .take(40)
                                    .collect();
                                eprintln!("  [DIAG MEM FACTS] root=#{root} {facts:?}");
                            }
                        }
                    }
                    continue;
                };
                let Some(no_ovf_step) = self.prove_no_overflow_add(dag, off_node, wb_n) else {
                    continue;
                };
                let sub_range = if (!is_load
                    && uws_x86_ct::symbolic::domain::region_uses_overrides_exec(reg_spec.kind))
                    || matches!(
                        reg_spec.default_class,
                        RegionDefault::StridedSecretRanges { .. }
                    ) {
                    self.try_infer_mem_sub_range(
                        dag,
                        off_node,
                        wb_add_node,
                        wb,
                        reg_spec.len_node,
                        Some(no_ovf_step),
                    )
                } else {
                    None
                };
                let stride_slot = self.try_infer_mem_stride_slot(dag, reg_spec, off_node, wb);
                let mut mc = MemAccessCert {
                    base_node,
                    index_node,
                    raw_addr_node,
                    addr_node: canon_addr,
                    addr_eq_step,
                    region_idx: r_idx,
                    const_off: None,
                    off_node,
                    off_add_node,
                    off_eq_step,
                    wb_add_node,
                    no_ovf_step: Some(no_ovf_step),
                    bound_step: Some(bound_step),
                    load_pub_node,
                    sub_range,
                    stride_slot,
                    inv_val_cert: None,
                };
                if check_mem_addr_is_node(
                    &dag.nodes,
                    dag.num_vars,
                    &self.steps,
                    regs,
                    addr,
                    fallthrough,
                    &mc,
                ) {
                    if check_mem_access_in_bounds(
                        &dag.nodes,
                        dag.num_vars,
                        regions,
                        rdata_base,
                        rdata,
                        &self.steps,
                        w,
                        &mc,
                    ) {
                        return Some(mc);
                    }
                    if mc.stride_slot.is_some() {
                        mc.stride_slot = None;
                        if check_mem_access_in_bounds(
                            &dag.nodes,
                            dag.num_vars,
                            regions,
                            rdata_base,
                            rdata,
                            &self.steps,
                            w,
                            &mc,
                        ) {
                            return Some(mc);
                        }
                    }
                }
            }
        }
        None
    }

    pub fn try_infer_mem_stride_slot(
        &mut self,
        dag: &mut SymDag,
        reg_spec: MemRegionSpec,
        off_node: u16,
        wb: u64,
    ) -> Option<MemStrideSlotCert> {
        let stride = match reg_spec.default_class {
            RegionDefault::StridedSecretRanges { stride, .. }
            | RegionDefault::StridedPubPrefix { stride, .. }
                if stride > 1 =>
            {
                stride
            }
            _ => return None,
        };
        let stride_u64 = stride as u64;
        let match_mul_node = |d: &SymDag, node: u16| -> Option<u16> {
            match d.nodes.get(node as usize).copied()? {
                SymNode::MulLo {
                    w: Width::W64,
                    a,
                    b,
                    ..
                } => {
                    if d.const_of(b) == Some(stride_u64) {
                        Some(a)
                    } else if d.const_of(a) == Some(stride_u64) {
                        Some(b)
                    } else {
                        None
                    }
                }
                SymNode::AddrVal {
                    base: None,
                    index: Some(ix),
                    scale,
                    disp: 0,
                    mask: u64::MAX,
                } if (scale as u64) == stride_u64 => Some(ix),
                _ => None,
            }
        };

        let (idx_node, mul_node, disp_total) = match dag.nodes.get(off_node as usize).copied()? {
            SymNode::MulLo { .. } => {
                let ix = match_mul_node(dag, off_node)?;
                (ix, off_node, 0u64)
            }
            SymNode::AddrVal {
                base: Some(bn),
                index: None,
                scale: 1,
                disp,
                mask: u64::MAX,
            } => {
                let ix = match_mul_node(dag, bn)?;
                (ix, bn, disp)
            }
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            } => {
                if let Some(d) = dag.const_of(b) {
                    let ix = match_mul_node(dag, a)?;
                    (ix, a, d)
                } else if let Some(d) = dag.const_of(a) {
                    let ix = match_mul_node(dag, b)?;
                    (ix, b, d)
                } else {
                    return None;
                }
            }
            SymNode::AddrVal {
                base: None,
                index: Some(ix),
                scale,
                disp,
                mask: u64::MAX,
            } if (scale as u32) == stride => {
                let m_n = if disp == 0 {
                    off_node
                } else {
                    dag.addr_val(None, Some(ix), scale, 0, u64::MAX)
                };
                (ix, m_n, disp)
            }
            _ => return None,
        };

        let start_u64 = (disp_total / stride_u64) * stride_u64;
        let field_u64 = disp_total % stride_u64;
        if field_u64 + wb > stride_u64 {
            return None;
        }
        let start_off = u32::try_from(start_u64).ok()?;
        let field_off = u32::try_from(field_u64).ok()?;
        if start_off % stride != 0 {
            return None;
        }

        let mut cands: Vec<u32> = Vec::new();
        if let Some(m) = self.tight_const_max_of(dag, idx_node) {
            if let Ok(mc) = u32::try_from(m.saturating_add(1)) {
                if mc > 0 {
                    cands.push(mc);
                }
            }
        }
        if let Some(rl) = dag.const_of(reg_spec.len_node) {
            if let Some(rem) = rl.checked_sub(start_u64) {
                if let Ok(mc) = u32::try_from(rem / stride_u64) {
                    if mc > 0 && !cands.contains(&mc) {
                        cands.push(mc);
                    }
                }
            }
        }

        for max_count in cands {
            let span128 = (start_off as u128) + (max_count as u128) * (stride as u128);
            if span128 > (u32::MAX as u128) - 8 {
                continue;
            }
            let (s_try, n_try) = (self.steps.len(), dag.nodes.len());
            let ult_c = dag.const_u64(max_count as u64);
            if let Some(idx_bound_step) = self.prove_ult(dag, idx_node, ult_c) {
                return Some(MemStrideSlotCert {
                    start_off,
                    stride,
                    field_off,
                    max_count,
                    idx_node,
                    idx_bound_step,
                    mul_node,
                    mul_eq_step: None,
                });
            }
            self.rollback_to(dag, s_try, n_try);
            let ule_c = dag.const_u64((max_count - 1) as u64);
            if let Some(idx_bound_step) = self.prove_ule(dag, idx_node, ule_c) {
                return Some(MemStrideSlotCert {
                    start_off,
                    stride,
                    field_off,
                    max_count,
                    idx_node,
                    idx_bound_step,
                    mul_node,
                    mul_eq_step: None,
                });
            }
            self.rollback_to(dag, s_try, n_try);
        }
        None
    }
    fn try_infer_mem_sub_range(
        &mut self,
        dag: &mut SymDag,
        off_node: u16,
        wb_add_node: u16,
        wb: u64,
        reg_len_node: u16,
        no_ovf_step: Option<u16>,
    ) -> Option<MemSubRangeCert> {
        let disp_lo = match dag.nodes.get(off_node as usize).copied() {
            Some(SymNode::AddrVal {
                disp,
                mask: u64::MAX,
                ..
            }) => disp,
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            }) => dag.const_of(a).or_else(|| dag.const_of(b)).unwrap_or(0),
            _ => dag.as_base_plus_disp(off_node).1,
        };
        let cand_lo: u32 = if disp_lo > 0 && disp_lo <= (u32::MAX as u64) {
            disp_lo as u32
        } else {
            0
        };
        let (lo, lo_const_node, lo_step) = if cand_lo > 0 {
            let lcn = dag.const_u64(cand_lo as u64);
            if let Some(ls) = self.prove_ule(dag, lcn, off_node) {
                (cand_lo, lcn, Some(ls))
            } else {
                (0u32, 0u16, None)
            }
        } else {
            (0u32, 0u16, None)
        };

        let mut hi_cands: Vec<u32> = Vec::new();
        if let Some(max_off) = self.tight_const_max_of(dag, off_node) {
            if let Some(end) = max_off.checked_add(wb) {
                if let Ok(end32) = u32::try_from(end) {
                    hi_cands.push(end32);
                }
            }
        }
        if wb > 1 {
            if let Some(max_end) = self.tight_const_max_of(dag, wb_add_node) {
                if let Ok(end32) = u32::try_from(max_end) {
                    if !hi_cands.contains(&end32) {
                        hi_cands.push(end32);
                    }
                }
            }
        }
        // When `off_node` is a sum `x + y` (or `x + y + d`), `tight_const_max_of` sums component
        // upper bounds independently even when a relational `Const(c) - x` or `Const(c) - y`
        // proves a tighter bound `x + y < c` (e.g. `Sha256::update` writing `self.buf[buf_len + i]`
        // where `i < data_len < 64 - buf_len`, so `hi = 64` preserves `self.buf_len` at `0x60`).
        let sum_xy_disp: Option<(u16, u16, u64)> = match dag.nodes.get(off_node as usize).copied() {
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            }) => Some((a, b, 0)),
            Some(SymNode::AddrVal {
                base: Some(a),
                index: Some(b),
                scale: 1,
                disp,
                mask: u64::MAX,
            }) if disp < (1u64 << 32) => Some((a, b, disp)),
            _ => None,
        };
        if let Some((sx, sy, sd)) = sum_xy_disp {
            let max_cand = hi_cands
                .iter()
                .copied()
                .min()
                .or_else(|| {
                    dag.const_of(reg_len_node)
                        .and_then(|rl| u32::try_from(rl).ok())
                })
                .unwrap_or(u32::MAX);
            for nd in &dag.nodes {
                if let SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: ca_n,
                    b: sb_n,
                    cf_in: AbsFlagPub::Const(false),
                } = *nd
                {
                    if sb_n == sx || sb_n == sy {
                        if let Some(c_val) = dag.const_of(ca_n) {
                            if let Some(end_lt) = c_val
                                .checked_add(sd)
                                .and_then(|v| v.checked_add(wb.saturating_sub(1)))
                            {
                                if let Ok(end32) = u32::try_from(end_lt) {
                                    if end32 > lo && end32 < max_cand && !hi_cands.contains(&end32)
                                    {
                                        hi_cands.push(end32);
                                    }
                                }
                            }
                            if let Some(end_le) =
                                c_val.checked_add(sd).and_then(|v| v.checked_add(wb))
                            {
                                if let Ok(end32) = u32::try_from(end_le) {
                                    if end32 > lo && end32 < max_cand && !hi_cands.contains(&end32)
                                    {
                                        hi_cands.push(end32);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let rl32_opt = dag
            .const_of(reg_len_node)
            .and_then(|rl| u32::try_from(rl).ok());
        hi_cands.retain(|&hi| rl32_opt.is_none_or(|rl32| hi < rl32));
        hi_cands.sort_unstable();
        let try_emit_hi = |ctx: &mut Self, dag: &mut SymDag, hi: u32| -> Option<MemSubRangeCert> {
            if hi < lo {
                return None;
            }
            // Only emit `MemSubRangeCert` if it actually narrows `[0, reg_len)`!
            if lo == 0 && dag.const_of(reg_len_node) == Some(hi as u64) {
                return None;
            }
            let hcn = dag.const_u64(hi as u64);
            if wb == 1 {
                let hs_opt = ctx.prove_ult(dag, off_node, hcn).or_else(|| {
                    if hi == 0 {
                        return None;
                    }
                    let pred_n = dag.const_u64((hi - 1) as u64);
                    let ule_s = ctx.prove_ule(dag, off_node, pred_n)?;
                    let ult_c = ctx.try_emit(
                        dag,
                        Constraint::Ult { a: pred_n, b: hcn },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    )?;
                    ctx.try_emit(
                        dag,
                        Constraint::Ult {
                            a: off_node,
                            b: hcn,
                        },
                        ProofRule::OrderBasic {
                            p1: Some(ule_s),
                            p2: Some(ult_c),
                        },
                    )
                });
                hs_opt.map(|hs| MemSubRangeCert {
                    lo,
                    hi,
                    lo_const_node,
                    hi_const_node: hcn,
                    lo_step,
                    hi_step: hs,
                })
            } else if no_ovf_step.is_some() {
                ctx.prove_ule(dag, wb_add_node, hcn)
                    .map(|hs| MemSubRangeCert {
                        lo,
                        hi,
                        lo_const_node,
                        hi_const_node: hcn,
                        lo_step,
                        hi_step: hs,
                    })
            } else {
                None
            }
        };
        for hi in hi_cands {
            if let Some(cert) = try_emit_hi(self, dag, hi) {
                return Some(cert);
            }
        }
        // Cold fallback before widening `hi` all the way to `reg_len` (which would wipe the
        // entire upper tail of the region, including Win64 callee-saved registers in
        // `[rl - 64, rl)` on `StackFrame`): try a slack-aware add-tree bound `< rl` first
        // (preferring `<= rl - 64` so saved registers survive), then direct `hi = rl - 64`.
        if let Some(rl32) = rl32_opt {
            let rl = rl32 as u64;
            let can_try = wb == 1 || no_ovf_step.is_some();
            if can_try && rl > (lo as u64).saturating_add(wb) {
                let target_node = if wb == 1 { off_node } else { wb_add_node };
                let mut lims: [Option<u64>; 2] = [None, None];
                let mut n_lims = 0usize;
                if rl > 64 {
                    let safe_end = rl - 64;
                    let safe_lim = if wb == 1 { safe_end - 1 } else { safe_end };
                    if safe_end > (lo as u64)
                        && self
                            .tight_const_max_of(dag, target_node)
                            .is_none_or(|m| m <= safe_lim)
                    {
                        lims[n_lims] = Some(safe_lim);
                        n_lims += 1;
                    }
                }
                let max_lim = if wb == 1 { rl - 2 } else { rl - 1 };
                if max_lim > (lo as u64) && (n_lims == 0 || lims[0] != Some(max_lim)) {
                    lims[n_lims] = Some(max_lim);
                    n_lims += 1;
                }
                for lim in lims[..n_lims].iter().flatten().copied() {
                    let (s0, n0) = (self.steps.len(), dag.nodes.len());
                    if let Some((u_step, k)) =
                        self.prove_ule_const_add_tree_inner(dag, target_node, lim, 8, false)
                    {
                        let hi_u64 = if wb == 1 { k + 1 } else { k };
                        if let Ok(hi) = u32::try_from(hi_u64) {
                            if hi >= lo && hi < rl32 {
                                let hcn = dag.const_u64(hi_u64);
                                let hs_opt = if wb == 1 {
                                    let ck = dag.const_u64(k);
                                    self.try_emit(
                                        dag,
                                        Constraint::Ult { a: ck, b: hcn },
                                        ProofRule::EvalConst {
                                            eq1: None,
                                            eq2: None,
                                            eq3: None,
                                        },
                                    )
                                    .and_then(|ult_c| {
                                        self.try_emit(
                                            dag,
                                            Constraint::Ult {
                                                a: off_node,
                                                b: hcn,
                                            },
                                            ProofRule::OrderBasic {
                                                p1: Some(u_step),
                                                p2: Some(ult_c),
                                            },
                                        )
                                    })
                                } else {
                                    Some(u_step)
                                };
                                if let Some(hs) = hs_opt {
                                    return Some(MemSubRangeCert {
                                        lo,
                                        hi,
                                        lo_const_node,
                                        hi_const_node: hcn,
                                        lo_step,
                                        hi_step: hs,
                                    });
                                }
                            }
                        }
                    }
                    self.rollback_to(dag, s0, n0);
                }
                if rl32 > 64 && rl32 - 64 >= lo {
                    if let Some(cert) = try_emit_hi(self, dag, rl32 - 64) {
                        return Some(cert);
                    }
                }
            }
            if let Some(cert) = try_emit_hi(self, dag, rl32) {
                return Some(cert);
            }
        }
        None
    }
    fn extract_symbolic_offsets(&mut self, dag: &mut SymDag, addr: u16, base: u16) -> Vec<u16> {
        let mut out = Vec::new();
        let push_hoisted_sum =
            |ctx: &ProofCtx, dag: &mut SymDag, out: &mut Vec<u16>, x: u16, y: u16, d_rem: u64| {
                let cands = [
                    SymNode::AddrVal {
                        base: Some(x),
                        index: Some(y),
                        scale: 1,
                        disp: 0,
                        mask: u64::MAX,
                    },
                    SymNode::AddrVal {
                        base: Some(y),
                        index: Some(x),
                        scale: 1,
                        disp: 0,
                        mask: u64::MAX,
                    },
                    SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: x,
                        b: y,
                        cf_in: AbsFlagPub::Const(false),
                    },
                    SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: y,
                        b: x,
                        cf_in: AbsFlagPub::Const(false),
                    },
                ];
                let mut sums: Vec<u16> = Vec::new();
                for node in cands {
                    if let Some(id) = dag.find(node) {
                        if !sums.contains(&id) {
                            sums.push(id);
                        }
                    }
                }
                let fallback_add = dag.alu_val(Width::W64, AluOp::Add, x, y);
                if !sums.contains(&fallback_add) {
                    sums.push(fallback_add);
                }
                sums.sort_by_key(|&s| ctx.tight_const_max_of(dag, s).unwrap_or(u64::MAX));
                for s in sums {
                    let c = if d_rem == 0 {
                        s
                    } else {
                        dag.addr_offset(s, d_rem)
                    };
                    if !out.contains(&c) {
                        out.push(c);
                    }
                }
            };
        let sum_pair_of = |dag: &SymDag, n: u16| -> Option<(u16, u16)> {
            match dag.nodes.get(n as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a,
                    b,
                    cf_in: AbsFlagPub::Const(false),
                })
                | Some(SymNode::AddrVal {
                    base: Some(a),
                    index: Some(b),
                    scale: 1,
                    disp: 0,
                    mask: u64::MAX,
                }) => Some((a, b)),
                _ => None,
            }
        };

        // `(base + off0) + d` (`AddrVal(Some(Add(base, off0)), None, _, d)`) -> `off0 + d`,
        // folding `off0 == m + d0` into `m + (d0 + d)` when the total stays non-negative.
        if let Some(SymNode::AddrVal {
            base: Some(b0),
            index: None,
            disp: d,
            mask: u64::MAX,
            ..
        }) = dag.nodes.get(addr as usize).copied()
        {
            if let Some(cb) = dag.const_of(base) {
                if d >= cb && (d - cb) < (1u64 << 32) {
                    if let Some((x, y)) = sum_pair_of(dag, b0) {
                        push_hoisted_sum(self, dag, &mut out, x, y, d - cb);
                    }
                }
            }
            let off0_opt = match dag.nodes.get(b0 as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: p,
                    b: q,
                    cf_in: AbsFlagPub::Const(false),
                }) => {
                    if p == base {
                        Some(q)
                    } else if q == base {
                        Some(p)
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(off0) = off0_opt {
                let folded = match dag.nodes.get(off0 as usize).copied() {
                    Some(SymNode::AddrVal {
                        base: Some(m),
                        index: None,
                        disp: d0,
                        mask: u64::MAX,
                        ..
                    }) => {
                        let t = d0.wrapping_add(d);
                        if t < (1u64 << 32) {
                            Some(if t == 0 { m } else { dag.addr_offset(m, t) })
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(f) = folded {
                    out.push(f);
                }
                let plain = dag.addr_offset(off0, d);
                if !out.contains(&plain) {
                    out.push(plain);
                }
            }
        }
        if let Some(SymNode::AddrVal {
            base: Some(b),
            index: Some(ix),
            scale,
            disp,
            mask: u64::MAX,
        }) = dag.nodes.get(addr as usize).copied()
        {
            if b == base {
                if scale == 1 {
                    if disp == 0 {
                        out.push(ix);
                    } else {
                        out.push(dag.addr_offset(ix, disp));
                    }
                } else {
                    out.push(dag.addr_val(None, Some(ix), scale, disp, u64::MAX));
                }
            } else {
                let (rb, db) = dag.as_base_plus_disp(b);
                if rb == base {
                    let tot_disp = db.wrapping_add(disp);
                    if scale == 1 {
                        if tot_disp == 0 {
                            out.push(ix);
                        } else {
                            out.push(dag.addr_offset(ix, tot_disp));
                        }
                    } else {
                        out.push(dag.addr_val(None, Some(ix), scale, tot_disp, u64::MAX));
                    }
                }
                if let (Some(cb), Some(cbase)) = (dag.const_of(b), dag.const_of(base)) {
                    if cb >= cbase {
                        if let Some(tot_disp) = (cb - cbase).checked_add(disp) {
                            let cand = if scale == 1 && tot_disp == 0 {
                                ix
                            } else if scale == 1 {
                                dag.addr_offset(ix, tot_disp)
                            } else {
                                dag.addr_val(None, Some(ix), scale, tot_disp, u64::MAX)
                            };
                            if !out.contains(&cand) {
                                out.push(cand);
                            }
                        }
                    }
                }
                if let Some((x, y)) = sum_pair_of(dag, b) {
                    let other_opt = if x == base {
                        Some(y)
                    } else if y == base {
                        Some(x)
                    } else {
                        None
                    };
                    if let Some(other) = other_opt {
                        let scaled = dag.addr_val(None, Some(ix), scale, disp, u64::MAX);
                        let cand = dag.alu_val(Width::W64, AluOp::Add, other, scaled);
                        if !out.contains(&cand) {
                            out.push(cand);
                        }
                    }
                } else if rb != b {
                    if let Some((x, y)) = sum_pair_of(dag, rb) {
                        let other_opt = if x == base {
                            Some(y)
                        } else if y == base {
                            Some(x)
                        } else {
                            None
                        };
                        if let Some(other) = other_opt {
                            let scaled = dag.addr_val(
                                None,
                                Some(ix),
                                scale,
                                db.wrapping_add(disp),
                                u64::MAX,
                            );
                            let cand = dag.alu_val(Width::W64, AluOp::Add, other, scaled);
                            if !out.contains(&cand) {
                                out.push(cand);
                            }
                        }
                    }
                }
                if scale == 1 {
                    let (rix, dix) = dag.as_base_plus_disp(ix);
                    let tot_disp = db.wrapping_add(dix).wrapping_add(disp);
                    if rix == base {
                        let cand = if tot_disp == 0 {
                            rb
                        } else {
                            dag.addr_offset(rb, tot_disp)
                        };
                        if !out.contains(&cand) {
                            out.push(cand);
                        }
                    }
                    if ix == base {
                        let cand = if disp == 0 {
                            b
                        } else {
                            dag.addr_offset(b, disp)
                        };
                        if !out.contains(&cand) {
                            out.push(cand);
                        }
                    }
                    if let Some(cb) = dag.const_of(base) {
                        if tot_disp >= cb && (tot_disp - cb) < (1u64 << 32) {
                            let d_rem = tot_disp - cb;
                            push_hoisted_sum(self, dag, &mut out, rb, rix, d_rem);
                            let b_off = if d_rem == 0 {
                                rb
                            } else {
                                dag.addr_offset(rb, d_rem)
                            };
                            let c1 = dag.alu_val(Width::W64, AluOp::Add, b_off, rix);
                            if !out.contains(&c1) {
                                out.push(c1);
                            }
                        }
                    }
                } else if let Some(cb) = dag.const_of(base) {
                    let tot_disp = db.wrapping_add(disp);
                    if tot_disp >= cb && (tot_disp - cb) < (1u64 << 32) {
                        let d_rem = tot_disp - cb;
                        let c1 = dag.addr_val(Some(rb), Some(ix), scale, d_rem, u64::MAX);
                        if !out.contains(&c1) {
                            out.push(c1);
                        }
                    }
                }
            }
        }
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(addr as usize).copied()
        {
            if a == base && !out.contains(&b) {
                out.push(b);
            }
            if b == base && !out.contains(&a) {
                out.push(a);
            }
            if let Some(cb) = dag.const_of(base) {
                let (ra, da) = dag.as_base_plus_disp(a);
                let (rb, db) = dag.as_base_plus_disp(b);
                if dag.const_of(a).is_none() && dag.const_of(b).is_none() {
                    let tot_disp = da.wrapping_add(db);
                    if tot_disp >= cb && (tot_disp - cb) < (1u64 << 32) {
                        push_hoisted_sum(self, dag, &mut out, ra, rb, tot_disp - cb);
                    }
                } else if let Some(ca) = dag.const_of(a) {
                    if ca >= cb && (ca - cb) < (1u64 << 32) {
                        let d_rem = ca - cb;
                        if let Some((x, y)) = sum_pair_of(dag, b) {
                            push_hoisted_sum(self, dag, &mut out, x, y, d_rem);
                        }
                        let cand = if d_rem == 0 {
                            b
                        } else {
                            dag.addr_offset(b, d_rem)
                        };
                        if !out.contains(&cand) {
                            out.push(cand);
                        }
                    }
                } else if let Some(c_b) = dag.const_of(b) {
                    if c_b >= cb && (c_b - cb) < (1u64 << 32) {
                        let d_rem = c_b - cb;
                        if let Some((x, y)) = sum_pair_of(dag, a) {
                            push_hoisted_sum(self, dag, &mut out, x, y, d_rem);
                        }
                        let cand = if d_rem == 0 {
                            a
                        } else {
                            dag.addr_offset(a, d_rem)
                        };
                        if !out.contains(&cand) {
                            out.push(cand);
                        }
                    }
                }
            }
        }
        // Peel nested `Add`/`Sub`/`AddrVal` trees rooted at `base`, e.g. `((base + head) + 8*q) + j`
        // or `(base + off1) - r11 + 8` -> `(off1 - r11) + 8`.
        fn peel_base_off(dag: &mut SymDag, n: u16, base: u16, depth: u8) -> Option<u16> {
            if depth == 0 {
                return None;
            }
            if n == base {
                return Some(dag.const_u64(0));
            }
            match dag.nodes.get(n as usize).copied()? {
                SymNode::AddrVal {
                    base: Some(b0),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                } => {
                    if b0 == base {
                        Some(dag.const_u64(disp))
                    } else if let Some(cb) = dag.const_of(base) {
                        if disp >= cb && (disp - cb) < (1u64 << 32) {
                            let d_rem = disp - cb;
                            Some(if d_rem == 0 {
                                b0
                            } else {
                                dag.addr_offset(b0, d_rem)
                            })
                        } else {
                            let bo = peel_base_off(dag, b0, base, depth - 1)?;
                            Some(if disp == 0 {
                                bo
                            } else {
                                dag.addr_offset(bo, disp)
                            })
                        }
                    } else {
                        let bo = peel_base_off(dag, b0, base, depth - 1)?;
                        Some(if disp == 0 {
                            bo
                        } else {
                            dag.addr_offset(bo, disp)
                        })
                    }
                }
                SymNode::AddrVal {
                    base: Some(b0),
                    index: Some(ix),
                    scale: 1,
                    disp,
                    mask: u64::MAX,
                } => {
                    if b0 == base {
                        Some(if disp == 0 {
                            ix
                        } else {
                            dag.addr_offset(ix, disp)
                        })
                    } else if ix == base {
                        Some(if disp == 0 {
                            b0
                        } else {
                            dag.addr_offset(b0, disp)
                        })
                    } else if let Some(bo) = peel_base_off(dag, b0, base, depth - 1) {
                        let sum = if dag.const_of(bo) == Some(0) {
                            ix
                        } else {
                            dag.alu_val(Width::W64, AluOp::Add, bo, ix)
                        };
                        Some(if disp == 0 {
                            sum
                        } else {
                            dag.addr_offset(sum, disp)
                        })
                    } else if let Some(io) = peel_base_off(dag, ix, base, depth - 1) {
                        let sum = if dag.const_of(io) == Some(0) {
                            b0
                        } else {
                            dag.alu_val(Width::W64, AluOp::Add, b0, io)
                        };
                        Some(if disp == 0 {
                            sum
                        } else {
                            dag.addr_offset(sum, disp)
                        })
                    } else {
                        None
                    }
                }
                SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: x,
                    b: y,
                    cf_in: AbsFlagPub::Const(false),
                } => {
                    if x == base {
                        Some(y)
                    } else if y == base {
                        Some(x)
                    } else if let Some(xo) = peel_base_off(dag, x, base, depth - 1) {
                        Some(if dag.const_of(xo) == Some(0) {
                            y
                        } else {
                            dag.alu_val(Width::W64, AluOp::Add, xo, y)
                        })
                    } else if let Some(yo) = peel_base_off(dag, y, base, depth - 1) {
                        Some(if dag.const_of(yo) == Some(0) {
                            x
                        } else {
                            dag.alu_val(Width::W64, AluOp::Add, x, yo)
                        })
                    } else {
                        None
                    }
                }
                SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: x,
                    b: y,
                    cf_in: AbsFlagPub::Const(false),
                } => {
                    let xo = peel_base_off(dag, x, base, depth - 1)?;
                    Some(dag.alu_val(Width::W64, AluOp::Sub, xo, y))
                }
                SymNode::Const(c) => {
                    if let Some(cb) = dag.const_of(base) {
                        if c >= cb && (c - cb) < (1u64 << 32) {
                            Some(dag.const_u64(c - cb))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        if let Some(peeled) = peel_base_off(dag, addr, base, 5) {
            // If `peeled` is a 3..=5-term additive sum (e.g. `skip + (slot_idx*1520 + (rbp + 12))`)
            // where an existing DAG sum node `sum_ij` of two leaves has a strictly tighter
            // `tight_const_max_of` than the sum of their individual bounds (e.g. `skip + rbp <= 1500`
            // vs `1499 + 1499 = 2998`), emit regrouped offset candidates placing `sum_ij` intact.
            fn collect_add_leaves(
                dag: &SymDag,
                n: u16,
                leaves: &mut Vec<u16>,
                disp: &mut u64,
                budget: u8,
            ) -> bool {
                if budget == 0 || leaves.len() > 6 {
                    return false;
                }
                match dag.nodes.get(n as usize).copied() {
                    Some(SymNode::Const(c)) => {
                        *disp = disp.wrapping_add(c);
                        true
                    }
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a,
                        b,
                        cf_in: AbsFlagPub::Const(false),
                    }) => {
                        collect_add_leaves(dag, a, leaves, disp, budget - 1)
                            && collect_add_leaves(dag, b, leaves, disp, budget - 1)
                    }
                    Some(SymNode::AddrVal {
                        base: Some(b0),
                        index: None,
                        disp: d,
                        mask: u64::MAX,
                        ..
                    }) => {
                        *disp = disp.wrapping_add(d);
                        collect_add_leaves(dag, b0, leaves, disp, budget - 1)
                    }
                    Some(SymNode::AddrVal {
                        base: Some(b0),
                        index: Some(ix),
                        scale: 1,
                        disp: d,
                        mask: u64::MAX,
                    }) => {
                        *disp = disp.wrapping_add(d);
                        collect_add_leaves(dag, b0, leaves, disp, budget - 1)
                            && collect_add_leaves(dag, ix, leaves, disp, budget - 1)
                    }
                    Some(_) => {
                        leaves.push(n);
                        leaves.len() <= 6
                    }
                    None => false,
                }
            }
            let mut leaves: Vec<u16> = Vec::new();
            let mut tot_disp = 0u64;
            let leaves_ok = collect_add_leaves(dag, peeled, &mut leaves, &mut tot_disp, 8)
                && tot_disp < (1u64 << 32);
            if leaves_ok {
                // For a 2-leaf sum with positive displacement `(x + d) + y` (e.g.
                // `decrypt_tls13_record @ 0x14003577f`: `(record + offset + 5) + j`), hoist
                // `tot_disp` outside the coupled pair `(x + y) + d` so `x + y < inner_len`
                // combines cleanly with `inner_len + d <= record.len`.
                if leaves.len() == 2 && tot_disp > 0 {
                    push_hoisted_sum(self, dag, &mut out, leaves[0], leaves[1], tot_disp);
                }
                if (3..=5).contains(&leaves.len()) {
                    for i in 0..leaves.len() {
                        for j in (i + 1)..leaves.len() {
                            let (li, lj) = (leaves[i], leaves[j]);
                            let sum_cands = [
                                SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a: li,
                                    b: lj,
                                    cf_in: AbsFlagPub::Const(false),
                                },
                                SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a: lj,
                                    b: li,
                                    cf_in: AbsFlagPub::Const(false),
                                },
                                SymNode::AddrVal {
                                    base: Some(li),
                                    index: Some(lj),
                                    scale: 1,
                                    disp: 0,
                                    mask: u64::MAX,
                                },
                                SymNode::AddrVal {
                                    base: Some(lj),
                                    index: Some(li),
                                    scale: 1,
                                    disp: 0,
                                    mask: u64::MAX,
                                },
                            ];
                            let best_pair = sum_cands
                                .into_iter()
                                .filter_map(|node| {
                                    let id = dag.find(node)?;
                                    let m = self.tight_const_max_of(dag, id)?;
                                    Some((id, m))
                                })
                                .min_by_key(|&(_, m)| m);
                            let Some((sum_ij, m_ij)) = best_pair else {
                                continue;
                            };
                            let naive_ij = self.tight_const_max_of(dag, li).and_then(|a| {
                                self.tight_const_max_of(dag, lj)
                                    .and_then(|b| a.checked_add(b))
                            });
                            if naive_ij.is_some_and(|n| m_ij >= n) {
                                continue;
                            }
                            let mut rest: Vec<u16> = leaves
                                .iter()
                                .enumerate()
                                .filter_map(|(k, &v)| if k != i && k != j { Some(v) } else { None })
                                .collect();
                            let mut acc = rest.remove(0);
                            for r in rest {
                                acc = dag.alu_val(Width::W64, AluOp::Add, acc, r);
                            }
                            let grouped_outer = if tot_disp == 0 {
                                dag.alu_val(Width::W64, AluOp::Add, acc, sum_ij)
                            } else {
                                let s_all = dag.alu_val(Width::W64, AluOp::Add, acc, sum_ij);
                                dag.addr_offset(s_all, tot_disp)
                            };
                            if !out.contains(&grouped_outer) {
                                out.push(grouped_outer);
                            }
                            if tot_disp != 0 {
                                let sum_ij_d = dag.addr_offset(sum_ij, tot_disp);
                                let grouped_inner =
                                    dag.alu_val(Width::W64, AluOp::Add, acc, sum_ij_d);
                                if !out.contains(&grouped_inner) {
                                    out.push(grouped_inner);
                                }
                            }
                        }
                    }
                }
            }
            if let Some((px, py)) = sum_pair_of(dag, peeled) {
                push_hoisted_sum(self, dag, &mut out, px, py, 0);
            } else if let Some(SymNode::AddrVal {
                base: Some(pb),
                index: None,
                disp: pd,
                mask: u64::MAX,
                ..
            }) = dag.nodes.get(peeled as usize).copied()
            {
                if pd < (1u64 << 32) {
                    if let Some((px, py)) = sum_pair_of(dag, pb) {
                        push_hoisted_sum(self, dag, &mut out, px, py, pd);
                    }
                }
            }
            if !out.contains(&peeled) {
                out.push(peeled);
            }
            // Fallback groupings when `normalize_node` associated a multi-term nested-slice
            // offset in a different order than the slice hierarchy (e.g. `Inc(base + san_start) +
            // gn_body + k` peeling to `gn_body + (san_start + (k + 1))` instead of
            // `san_start + (gn_body + (k + 1))`): try attaching `tot_disp` to each leaf for
            // 2-leaf sums, and each choice of outer leaf for 3-leaf sums.
            if leaves_ok {
                if leaves.len() == 2 && tot_disp > 0 {
                    let (a, b) = (leaves[0], leaves[1]);
                    for (outer, inner) in [(a, b), (b, a)] {
                        let inner_d = dag.addr_offset(inner, tot_disp);
                        let cand = dag.alu_val(Width::W64, AluOp::Add, outer, inner_d);
                        if !out.contains(&cand) {
                            out.push(cand);
                        }
                    }
                } else if leaves.len() == 3 {
                    for i in 0..3 {
                        let outer = leaves[i];
                        let x = leaves[(i + 1) % 3];
                        let y = leaves[(i + 2) % 3];
                        if tot_disp == 0 {
                            let inner = dag.alu_val(Width::W64, AluOp::Add, x, y);
                            let cand = dag.alu_val(Width::W64, AluOp::Add, outer, inner);
                            if !out.contains(&cand) {
                                out.push(cand);
                            }
                        } else {
                            let xy = dag.alu_val(Width::W64, AluOp::Add, x, y);
                            let xy_d = dag.addr_offset(xy, tot_disp);
                            let c0 = dag.alu_val(Width::W64, AluOp::Add, outer, xy_d);
                            if !out.contains(&c0) {
                                out.push(c0);
                            }
                            for (p, q) in [(x, y), (y, x)] {
                                let q_d = dag.addr_offset(q, tot_disp);
                                let pq = dag.alu_val(Width::W64, AluOp::Add, p, q_d);
                                let c1 = dag.alu_val(Width::W64, AluOp::Add, outer, pq);
                                if !out.contains(&c1) {
                                    out.push(c1);
                                }
                            }
                        }
                    }
                }
            }
        }
        // `Add(x, y)` or `AddrVal(x, y, 1, 0)` where `y` (or `x`) is a pointer `>= base`
        // (e.g. `Ite(cond, rdata_ptr1, rdata_ptr2)` or a slice `Var` with `Ule(base, ptr)`):
        // emit `Add(x, Sub(y, base))` / `Add(Sub(x, base), y)` directly.
        let add_pair_opt = match dag.nodes.get(addr as usize).copied() {
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: ax,
                b: ay,
                cf_in: AbsFlagPub::Const(false),
            })
            | Some(SymNode::AddrVal {
                base: Some(ax),
                index: Some(ay),
                scale: 1,
                disp: 0,
                mask: u64::MAX,
            }) => Some((ax, ay)),
            _ => None,
        };
        if let Some((ax, ay)) = add_pair_opt {
            if let Some(cb) = dag.const_of(base) {
                if cb >= 0x10000 {
                    let is_ptr_ge_base = |ctx: &ProofCtx, dag: &SymDag, p: u16| -> bool {
                        ctx.find_step(&Constraint::Ule { a: base, b: p }).is_some()
                            || ctx
                                .tight_const_max_of(dag, p)
                                .is_some_and(|m| m >= cb && m - cb < (1u64 << 32))
                    };
                    if is_ptr_ge_base(self, dag, ay) {
                        let sub_y = dag.alu_val(Width::W64, AluOp::Sub, ay, base);
                        let cand = dag.alu_val(Width::W64, AluOp::Add, ax, sub_y);
                        if !out.contains(&cand) {
                            out.push(cand);
                        }
                    }
                    // Also handle re-associated `Add(ax, Add(ay1, ay2))` where `ay2 >= base`
                    // (e.g. `Add(offset, Add(i, rdata_ptr))` -> `Add(Add(offset, i), Sub(rdata_ptr, base))`).
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: ay1,
                        b: ay2,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(ay as usize).copied()
                    {
                        if is_ptr_ge_base(self, dag, ay2) {
                            let sum_x1 = dag.alu_val(Width::W64, AluOp::Add, ax, ay1);
                            let sub_2 = dag.alu_val(Width::W64, AluOp::Sub, ay2, base);
                            let cand = dag.alu_val(Width::W64, AluOp::Add, sum_x1, sub_2);
                            if !out.contains(&cand) {
                                out.push(cand);
                            }
                        }
                        if is_ptr_ge_base(self, dag, ay1) {
                            let sum_x2 = dag.alu_val(Width::W64, AluOp::Add, ax, ay2);
                            let sub_1 = dag.alu_val(Width::W64, AluOp::Sub, ay1, base);
                            let cand = dag.alu_val(Width::W64, AluOp::Add, sum_x2, sub_1);
                            if !out.contains(&cand) {
                                out.push(cand);
                            }
                        }
                    }
                    if is_ptr_ge_base(self, dag, ax) {
                        let sub_x = dag.alu_val(Width::W64, AluOp::Sub, ax, base);
                        // Put `sub_x` second so `Add(base, Add(ay, Sub(ax, base)))` cancels via
                        // `normalize_node`'s right-associated `Add(ca, Add(y, Sub(w, p)))` rule.
                        let cand = dag.alu_val(Width::W64, AluOp::Add, ay, sub_x);
                        if !out.contains(&cand) {
                            out.push(cand);
                        }
                    }
                }
            }
        }
        // General additive tree containing a pointer `p` with `Ule(base, p)` (for `.rdata` / static bases `>= 0x10000`),
        // e.g. `AddrVal(AddrVal(src_off, rdata_ptr, 1, 1), k, 1, 0)` -> `Add(Sub(rdata_ptr, base), AddrVal(src_off, k, 1, 1))`.
        if let Some(cb) = dag.const_of(base) {
            if cb >= 0x10000 {
                fn collect_leaves_for_ptr(
                    dag: &SymDag,
                    n: u16,
                    leaves: &mut Vec<u16>,
                    k: &mut u64,
                    depth: u8,
                ) {
                    if depth == 0 || leaves.len() > 8 {
                        leaves.push(n);
                        return;
                    }
                    match dag.nodes.get(n as usize).copied() {
                        Some(SymNode::Const(c)) => *k = k.wrapping_add(c),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a,
                            b,
                            cf_in: AbsFlagPub::Const(false),
                        }) => {
                            collect_leaves_for_ptr(dag, a, leaves, k, depth - 1);
                            collect_leaves_for_ptr(dag, b, leaves, k, depth - 1);
                        }
                        Some(SymNode::AddrVal {
                            base: Some(b),
                            index: None,
                            disp,
                            mask: u64::MAX,
                            ..
                        }) => {
                            *k = k.wrapping_add(disp);
                            collect_leaves_for_ptr(dag, b, leaves, k, depth - 1);
                        }
                        Some(SymNode::AddrVal {
                            base: Some(b),
                            index: Some(ix),
                            scale: 1,
                            disp,
                            mask: u64::MAX,
                        }) => {
                            *k = k.wrapping_add(disp);
                            collect_leaves_for_ptr(dag, b, leaves, k, depth - 1);
                            collect_leaves_for_ptr(dag, ix, leaves, k, depth - 1);
                        }
                        Some(SymNode::UnaryVal {
                            un_op: UnaryOp::Inc,
                            w: Width::W64,
                            a,
                        }) => {
                            *k = k.wrapping_add(1);
                            collect_leaves_for_ptr(dag, a, leaves, k, depth - 1);
                        }
                        _ => leaves.push(n),
                    }
                }
                let mut leaves = Vec::new();
                let mut disp_k = 0u64;
                collect_leaves_for_ptr(dag, addr, &mut leaves, &mut disp_k, 5);
                if leaves.len() >= 2 && leaves.len() <= 6 {
                    if let Some(p_idx) = leaves
                        .iter()
                        .position(|&l| self.find_step(&Constraint::Ule { a: base, b: l }).is_some())
                    {
                        let ptr_n = leaves[p_idx];
                        let sub_p = dag.alu_val(Width::W64, AluOp::Sub, ptr_n, base);
                        let rest: Vec<u16> = leaves
                            .iter()
                            .enumerate()
                            .filter_map(|(i, &l)| if i != p_idx { Some(l) } else { None })
                            .collect();
                        let rest_sum = match rest.len() {
                            1 => {
                                if disp_k == 0 {
                                    rest[0]
                                } else {
                                    dag.addr_offset(rest[0], disp_k)
                                }
                            }
                            2 => dag.addr_val(Some(rest[0]), Some(rest[1]), 1, disp_k, u64::MAX),
                            _ => {
                                let mut acc = rest[0];
                                for &r in &rest[1..] {
                                    acc = dag.alu_val(Width::W64, AluOp::Add, acc, r);
                                }
                                if disp_k == 0 {
                                    acc
                                } else {
                                    dag.addr_offset(acc, disp_k)
                                }
                            }
                        };
                        let cand = dag.alu_val(Width::W64, AluOp::Add, rest_sum, sub_p);
                        if !out.contains(&cand) {
                            out.push(cand);
                        }
                    }
                }
            }
        }
        // Displaced sub-slice pointer offsets: if `addr == a_root + [ix] + a_disp` and `Ule(sub_base, a_root)`
        // where `sub_base == base + sd` (`1 <= sd <= 65536`) or `sub_base == base + sub_off`, push the
        // reconstructed offset from `base` (e.g. `sub_off + (a_root - sub_base) + a_disp`).
        let mut root_variants: Vec<(u16, Option<u16>, u64)> = Vec::new();
        let (a_root0, a_disp0) = dag.as_base_plus_disp(addr);
        if a_disp0 < (1u64 << 32) {
            root_variants.push((a_root0, None, a_disp0));
        }
        match dag.nodes.get(addr as usize).copied() {
            Some(SymNode::AddrVal {
                base: Some(b),
                index: Some(ix),
                scale: 1,
                disp,
                mask: u64::MAX,
            }) if disp < (1u64 << 32) => {
                root_variants.push((b, Some(ix), disp));
                root_variants.push((ix, Some(b), disp));
            }
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            }) => {
                root_variants.push((a, Some(b), 0));
                root_variants.push((b, Some(a), 0));
            }
            _ => {}
        }
        let base_const = dag.const_of(base);
        for (a_root, extra_ix, a_disp) in root_variants {
            let sub_nodes: Vec<u16> = self
                .ule_by_rhs
                .get(&a_root)
                .into_iter()
                .flatten()
                .filter_map(|&si| {
                    if let Constraint::Ule { a: sb_node, .. } = self.steps[si as usize].out {
                        Some(sb_node)
                    } else {
                        None
                    }
                })
                .collect();
            for sb_node in sub_nodes {
                let (sb, sd) = dag.as_base_plus_disp(sb_node);
                let const_sd = if sb == base && sd > 0 && sd <= 65536 {
                    Some(sd)
                } else if let (Some(rb), Some(ca)) = (base_const, dag.const_of(sb_node)) {
                    if ca > rb && (ca - rb) <= 65536 {
                        Some(ca - rb)
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some(sd) = const_sd {
                    let rel = dag.alu_val(Width::W64, AluOp::Sub, a_root, sb_node);
                    let cand = match extra_ix {
                        None => dag.addr_offset(rel, sd.wrapping_add(a_disp)),
                        Some(ix) => {
                            let r_ix = dag.alu_val(Width::W64, AluOp::Add, rel, ix);
                            dag.addr_offset(r_ix, sd.wrapping_add(a_disp))
                        }
                    };
                    if !out.contains(&cand) {
                        out.push(cand);
                    }
                    let sd_n = dag.const_u64(sd);
                    let rel_tail = match (extra_ix, a_disp) {
                        (None, 0) => rel,
                        (None, d) => dag.addr_offset(rel, d),
                        (Some(ix), 0) => dag.alu_val(Width::W64, AluOp::Add, rel, ix),
                        (Some(ix), d) => {
                            let r_ix = dag.alu_val(Width::W64, AluOp::Add, rel, ix);
                            dag.addr_offset(r_ix, d)
                        }
                    };
                    let cand_split = dag.alu_val(Width::W64, AluOp::Add, sd_n, rel_tail);
                    if !out.contains(&cand_split) {
                        out.push(cand_split);
                    }
                    if let Some(ix) = extra_ix {
                        if a_disp != 0 {
                            let (ix_b, ix_d0) = dag.as_base_plus_disp(ix);
                            let ix_d = if ix_d0 <= 256 {
                                dag.addr_offset(ix_b, ix_d0.wrapping_add(a_disp))
                            } else {
                                dag.addr_offset(ix, a_disp)
                            };
                            let r_ixd = dag.alu_val(Width::W64, AluOp::Add, rel, ix_d);
                            let cand_grp = dag.alu_val(Width::W64, AluOp::Add, sd_n, r_ixd);
                            if !out.contains(&cand_grp) {
                                out.push(cand_grp);
                            }
                        }
                    }
                } else if sb_node != base {
                    if let Some(sub_off) = peel_base_off(dag, sb_node, base, 5) {
                        let rel = dag.alu_val(Width::W64, AluOp::Sub, a_root, sb_node);
                        match (extra_ix, a_disp) {
                            (None, 0) => {
                                let cand = dag.alu_val(Width::W64, AluOp::Add, sub_off, rel);
                                if !out.contains(&cand) {
                                    out.push(cand);
                                }
                            }
                            (None, d) => {
                                let rel_d = dag.addr_offset(rel, d);
                                let cand1 = dag.alu_val(Width::W64, AluOp::Add, sub_off, rel_d);
                                if !out.contains(&cand1) {
                                    out.push(cand1);
                                }
                                let sum_sr = dag.alu_val(Width::W64, AluOp::Add, sub_off, rel);
                                let cand2 = dag.addr_offset(sum_sr, d);
                                if !out.contains(&cand2) {
                                    out.push(cand2);
                                }
                            }
                            (Some(ix), 0) => {
                                let r_ix = dag.alu_val(Width::W64, AluOp::Add, rel, ix);
                                let cand1 = dag.alu_val(Width::W64, AluOp::Add, sub_off, r_ix);
                                if !out.contains(&cand1) {
                                    out.push(cand1);
                                }
                                let sum_sr = dag.alu_val(Width::W64, AluOp::Add, sub_off, rel);
                                let cand2 = dag.alu_val(Width::W64, AluOp::Add, sum_sr, ix);
                                if !out.contains(&cand2) {
                                    out.push(cand2);
                                }
                            }
                            (Some(ix), d) => {
                                let r_ix = dag.addr_val(Some(rel), Some(ix), 1, d, u64::MAX);
                                let cand1 = dag.alu_val(Width::W64, AluOp::Add, sub_off, r_ix);
                                if !out.contains(&cand1) {
                                    out.push(cand1);
                                }
                                let sum_sr = dag.alu_val(Width::W64, AluOp::Add, sub_off, rel);
                                let cand2 = dag.addr_val(Some(sum_sr), Some(ix), 1, d, u64::MAX);
                                if !out.contains(&cand2) {
                                    out.push(cand2);
                                }
                                let ix_d = dag.addr_offset(ix, d);
                                let r_ixd = dag.alu_val(Width::W64, AluOp::Add, rel, ix_d);
                                let cand3 = dag.alu_val(Width::W64, AluOp::Add, sub_off, r_ixd);
                                if !out.contains(&cand3) {
                                    out.push(cand3);
                                }
                            }
                        }
                    }
                }
            }
        }
        let sub_off = dag.alu_val(Width::W64, AluOp::Sub, addr, base);
        let (norm_sub, _) = self.normalize_node(dag, sub_off);
        if !out.contains(&norm_sub) {
            out.push(norm_sub);
        }
        if !out.contains(&sub_off) {
            out.push(sub_off);
        }
        out
    }

    /// Build a validated `MemAccessCert` for a vector access of `n` bytes (`1 <= n <= 32`).
    #[allow(clippy::too_many_arguments)]
    /// Prove `Ule(Add(off_node, wb), len_node)` by folding a constant displacement on either:
    /// - 1-level: `Add(AddrVal(b, d0), wb)` / `Add(Add(b, d0), wb)` -> `Add(b, d0 + wb)`
    /// - 2-level: `Add(Add(rel, AddrVal(ix, d0)), wb)` -> `Add(rel, AddrVal(ix, d0 + wb))`
    ///   (e.g. unrolled SIMD loads `[r9 + 16]` after a preceding loop where `r9 = pt + (k8*512 + (k1*64 + 512))`).
    fn try_prove_ule_reassoc_disp(
        &mut self,
        dag: &mut SymDag,
        off_node: u16,
        wb: u64,
        wb_add_node: u16,
        len_node: u16,
    ) -> Option<u16> {
        let (off_base, d0) = dag.as_base_plus_disp(off_node);
        if off_base != off_node && d0 > 0 && d0 < (1u64 << 32) {
            if let Some(d_sum) = d0.checked_add(wb) {
                let (s_f, n_f) = (self.steps.len(), dag.nodes.len());
                let c_sum = dag.const_u64(d_sum);
                let flat = dag.alu_val(Width::W64, AluOp::Add, off_base, c_sum);
                if let Some(u_flat) = self.prove_ule(dag, flat, len_node) {
                    if let Some(eq_flat) = self.prove_eq(dag, flat, wb_add_node) {
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Ule {
                                a: wb_add_node,
                                b: len_node,
                            },
                            ProofRule::SubstConstraint {
                                c_idx: u_flat,
                                eq_idx: eq_flat,
                            },
                        ) {
                            return Some(st);
                        }
                    }
                }
                self.rollback_to(dag, s_f, n_f);
            }
        }
        if let Some(SymNode::AddrVal {
            base: None,
            index: Some(ix),
            scale,
            disp: d0,
            mask: u64::MAX,
        }) = dag.nodes.get(off_node as usize).copied()
        {
            if scale >= 2 && d0 < (1u64 << 32) {
                if let Some(d_sum) = d0.checked_add(wb) {
                    let (s_f, n_f) = (self.steps.len(), dag.nodes.len());
                    let flat = dag.addr_val(None, Some(ix), scale, d_sum, u64::MAX);
                    if let Some(u_flat) = self.prove_ule(dag, flat, len_node) {
                        if let Some(eq_flat) = self.prove_eq(dag, flat, wb_add_node) {
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: wb_add_node,
                                    b: len_node,
                                },
                                ProofRule::SubstConstraint {
                                    c_idx: u_flat,
                                    eq_idx: eq_flat,
                                },
                            ) {
                                return Some(st);
                            }
                        }
                    }
                    self.rollback_to(dag, s_f, n_f);
                }
            }
        }
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: rel,
            b: ix_d,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(off_node as usize).copied()
        {
            let (ix_base, d0) = dag.as_base_plus_disp(ix_d);
            if ix_base != ix_d && d0 > 0 && d0 < (1u64 << 32) {
                if let Some(d_sum) = d0.checked_add(wb) {
                    let (s_f, n_f) = (self.steps.len(), dag.nodes.len());
                    let ix_dw = dag.addr_offset(ix_base, d_sum);
                    let shifted = dag.alu_val(Width::W64, AluOp::Add, rel, ix_dw);
                    if let Some(u_sh) = self.prove_ule(dag, shifted, len_node) {
                        if let Some(eq_sh) = self.prove_eq(dag, shifted, wb_add_node) {
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: wb_add_node,
                                    b: len_node,
                                },
                                ProofRule::SubstConstraint {
                                    c_idx: u_sh,
                                    eq_idx: eq_sh,
                                },
                            ) {
                                return Some(st);
                            }
                        }
                    }
                    self.rollback_to(dag, s_f, n_f);
                    // Also try splitting `d_sum = c_sub + rem` whenever a `Sub(y, c_sub)` bound
                    // exists (e.g. a loop tail following a `c_sub`-stride loop: `512 + (k1*64 + rem)`).
                    let mut c_subs: Vec<u64> = Vec::new();
                    for nd in &dag.nodes {
                        let cs = match *nd {
                            SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                b,
                                cf_in: AbsFlagPub::Const(false),
                                ..
                            } => dag.const_of(b),
                            _ => None,
                        };
                        if let Some(c) = cs {
                            if c > 0 && c <= d_sum && d_sum - c > 0 && !c_subs.contains(&c) {
                                c_subs.push(c);
                                if c_subs.len() >= 4 {
                                    break;
                                }
                            }
                        }
                    }
                    for c_sub in c_subs {
                        let (s_c, n_c) = (self.steps.len(), dag.nodes.len());
                        let rem = d_sum - c_sub;
                        let c_sub_n = dag.const_u64(c_sub);
                        let rem_n = dag.const_u64(rem);
                        let ix_rem = dag.alu_val(Width::W64, AluOp::Add, ix_base, rem_n);
                        let inner = dag.alu_val(Width::W64, AluOp::Add, c_sub_n, ix_rem);
                        let shifted = dag.alu_val(Width::W64, AluOp::Add, rel, inner);
                        if let Some(u_sh) = self.prove_ule(dag, shifted, len_node) {
                            if let Some(eq_sh) = self.prove_eq(dag, shifted, wb_add_node) {
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: wb_add_node,
                                        b: len_node,
                                    },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_sh,
                                        eq_idx: eq_sh,
                                    },
                                ) {
                                    return Some(st);
                                }
                            }
                        }
                        self.rollback_to(dag, s_c, n_c);
                    }
                }
            }
        }
        None
    }

    pub fn prove_vec_mem_access(
        &mut self,
        dag: &mut SymDag,
        regions: &[MemRegionSpec],
        rdata_base: u64,
        rdata: &[u8],
        regs: &[AbsByte; 128],
        addr: MemAddr,
        fallthrough: u64,
        n: u64,
        is_load: bool,
    ) -> Option<MemAccessCert> {
        let base_w = match n {
            1 => Width::W8,
            2 => Width::W16,
            4 => Width::W32,
            8 | 16 | 32 => Width::W64,
            _ => return None,
        };
        let mut mc = self.prove_mem_access(
            dag,
            regions,
            rdata_base,
            rdata,
            regs,
            addr,
            fallthrough,
            base_w,
            is_load,
        )?;
        if n <= 8 {
            return Some(mc);
        }
        let reg_spec = regions.get(mc.region_idx as usize)?;
        let wb_n = dag.const_u64(n);
        if let Some(c_off) = mc.const_off {
            mc.wb_add_node = dag.const_u64((c_off as u64).checked_add(n)?);
            mc.no_ovf_step = None;
            mc.bound_step = if dag.const_of(reg_spec.len_node).is_some() {
                None
            } else {
                self.prove_ule(dag, mc.wb_add_node, reg_spec.len_node)
            };
        } else {
            let wb_add_node = dag.alu_val(Width::W64, AluOp::Add, mc.off_node, wb_n);
            mc.wb_add_node = wb_add_node;
            mc.no_ovf_step = self.prove_no_overflow_add(dag, mc.off_node, wb_n);
            mc.bound_step = self
                .prove_ule(dag, wb_add_node, reg_spec.len_node)
                .or_else(|| {
                    self.try_prove_ule_reassoc_disp(
                        dag,
                        mc.off_node,
                        n,
                        wb_add_node,
                        reg_spec.len_node,
                    )
                });
        }
        mc.load_pub_node = None;
        mc.sub_range = None;
        if check_mem_addr_is_node(
            &dag.nodes,
            dag.num_vars,
            &self.steps,
            regs,
            addr,
            fallthrough,
            &mc,
        ) && uws_x86_ct::symbolic::step::mem::check_mem_access_in_bounds_n(
            &dag.nodes,
            dag.num_vars,
            regions,
            rdata_base,
            rdata,
            &self.steps,
            n,
            &mc,
        ) {
            Some(mc)
        } else {
            None
        }
    }
}
