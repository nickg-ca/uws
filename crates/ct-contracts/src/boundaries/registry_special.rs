//! Bespoke declared M2/M3 module contracts that require custom multi-region
//! or internal-field invariants (`IsrEoi`, `Sha256Update`, `Sha256Finalize`,
//! `TlsEncryptRecord`, `TlsDecryptRecord`). All other 90+ modules are generated
//! directly from `/// @ct_contract(...)` annotations in Rust source.

use uws_ct_dag::dag::{REG_R8, REG_R9, REG_RAX, REG_RCX, REG_RDX};
use uws_ct_explorer::contracts::types::{BoundaryModuleContract, BoundaryModuleId, DeclaredFnSpec};
use uws_x86_ct::isa::model::Width;
use uws_x86_ct::symbolic::domain::{
    Constraint, RegionDefault, RegionKind, SecRange, SecRangeTable,
};

use super::super::steady_state::build_uws_irq_eoi_isr_cert;
use super::registry::KernelContractEnv;

impl<'a> KernelContractEnv<'a> {
    fn traffic_keys_default(&self) -> RegionDefault {
        if self.m3_mode {
            let z = SecRange { start: 0, end: 0 };
            RegionDefault::StridedSecretRanges {
                stride: std::mem::size_of::<uws_tls::TrafficKeys>() as u32,
                num_ranges: 1,
                ranges: SecRangeTable {
                    r0: SecRange { start: 0, end: 44 },
                    r1: z,
                    r2: z,
                    r3: z,
                    r4: z,
                    r5: z,
                    r6: z,
                    r7: z,
                },
            }
        } else {
            RegionDefault::PubUnknown
        }
    }

    pub fn build_special_contract(
        &self,
        id: BoundaryModuleId,
        entry_rip: u64,
    ) -> Result<Option<BoundaryModuleContract>, String> {
        let budget = self.stack_budget(id, entry_rip);
        let rb = self.pe.rdata_base;
        let rd = &self.pe.rdata;
        let cb = self.pe.code_base;
        let cd = &self.pe.code;
        let irq = Some(self.isr_entry_rip);

        let res: Result<BoundaryModuleContract, String> = match id {
            BoundaryModuleId::IsrEoi => {
                let isr = build_uws_irq_eoi_isr_cert(self.pe, self.symbols)?;
                let spec = DeclaredFnSpec {
                    name: isr.name,
                    entry_rip: isr.entry_rip,
                    expected_irq_rip: isr.expected_irq_rip,
                    isr_frame_region: isr.isr_frame_region,
                    max_stack_bytes: 8,
                    num_func_vars: isr.num_func_vars,
                    num_exit_vars: isr.num_exit_vars,
                    entry_func_node_len: isr.entry_func_node_len,
                    ret_addr_node: isr.ret_addr_node,
                    func_nodes: isr.func_nodes,
                    preconditions: isr.preconditions,
                    precond_steps: isr.precond_steps,
                    postconditions: isr.postconditions,
                    regions: isr.regions,
                    region_invs: isr.region_invs,
                    entry_core: isr.entry_core,
                    entry_overrides: isr.entry_overrides,
                    exit_core: isr.exit_core,
                    exit_overrides: isr.exit_overrides,
                    alt_exit: isr.alt_exit,
                    entry_pub_ranges: Vec::new(),
                    exit_pub_ranges: Vec::new(),
                    alt_exit_pub_ranges: Vec::new(),
                    alt_exit_untouched_regions: 0,
                };
                Ok(BoundaryModuleContract::new(id, spec))
            }

            BoundaryModuleId::Sha256Update => {
                #[derive(Clone, Copy, PartialEq, Eq)]
                enum ShaUpdMode {
                    Pub,
                    Secret,
                    Rdata,
                }
                let build_upd = |mode: ShaUpdMode| -> Result<DeclaredFnSpec, String> {
                    let sname = match mode {
                        ShaUpdMode::Pub => "Sha256::update@pub",
                        ShaUpdMode::Secret => "Sha256::update",
                        ShaUpdMode::Rdata => "Sha256::update@rdata",
                    };
                    let mut b = self.new_builder(sname, entry_rip, irq, budget, 0);
                    self.add_rdata(&mut b);
                    let (self_ridx, self_ptr) = b.add_dynamic_region_const_len(
                        RegionKind::BufferRw,
                        0x70,
                        self.buf_default(true),
                    );
                    let v_buf_len = b.alloc_scalar_var();
                    let c63 = b.dag.const_u64(63);
                    b.add_precond(Constraint::Ule {
                        a: v_buf_len,
                        b: c63,
                    });
                    b.set_entry_override_u64_node(self_ridx, 0x60, v_buf_len);
                    let v_dlen = b.alloc_scalar_var();
                    let c_max_dlen =
                        b.dag
                            .const_u64(if mode == ShaUpdMode::Rdata { 63 } else { 65536 });
                    b.add_precond(Constraint::Ule {
                        a: v_dlen,
                        b: c_max_dlen,
                    });
                    let (dkind, ddef) = match mode {
                        ShaUpdMode::Pub => (RegionKind::StackArgRo, RegionDefault::PubUnknown),
                        ShaUpdMode::Secret => (RegionKind::SecretRo, RegionDefault::Secret),
                        ShaUpdMode::Rdata => (RegionKind::PublicRo, RegionDefault::Secret),
                    };
                    let (_, data_ptr) = b.add_dynamic_region_len_node(dkind, v_dlen, ddef);
                    b.set_entry_reg_node(REG_RCX, self_ptr);
                    b.set_entry_reg_node(REG_RDX, data_ptr);
                    b.set_entry_reg_node(REG_R8, v_dlen);
                    let self_prs = if self.m3_mode && mode == ShaUpdMode::Pub {
                        let c0 = b.dag.const_u64(0);
                        let c64 = b.dag.const_u64(64);
                        let c32 = b.dag.const_u64(32);
                        b.add_entry_pub_range(self_ridx, c0, c64);
                        b.add_entry_pub_range(self_ridx, c64, c32);
                        Some((c0, c64, c32))
                    } else {
                        None
                    };
                    if self.m3_mode {
                        let v_total_bytes = b.alloc_scalar_var();
                        b.set_entry_override_u64_node(self_ridx, 0x68, v_total_bytes);
                        b.preserve_nonvolatile_regs_as_param();
                    } else {
                        b.preserve_nonvolatile_regs_for_code(cb, cd);
                    }
                    b.freeze_entry(rb, rd)?;
                    if let Some((c0, c64, c32)) = self_prs {
                        b.add_exit_pub_range(self_ridx, c0, c64);
                        b.add_exit_pub_range(self_ridx, c64, c32);
                    }
                    if self.m3_mode {
                        let ev_total_bytes = b.alloc_exit_var();
                        b.set_exit_override_u64_node(self_ridx, 0x68, ev_total_bytes);
                    }
                    let ev_buf_len = b.alloc_exit_var();
                    let c63_ex = b.exit_const_u64(63);
                    b.set_exit_override_u64_node(self_ridx, 0x60, ev_buf_len);
                    b.add_postcond(Constraint::Ule {
                        a: ev_buf_len,
                        b: c63_ex,
                    });
                    b.build(rb, rd)
                };
                if self.m3_mode {
                    let mut contract = BoundaryModuleContract::new(id, build_upd(ShaUpdMode::Pub)?);
                    contract.alt_specs.push(build_upd(ShaUpdMode::Secret)?);
                    contract.alt_specs.push(build_upd(ShaUpdMode::Rdata)?);
                    Ok(contract)
                } else {
                    let mut contract =
                        BoundaryModuleContract::new(id, build_upd(ShaUpdMode::Secret)?);
                    contract.alt_specs.push(build_upd(ShaUpdMode::Rdata)?);
                    Ok(contract)
                }
            }

            BoundaryModuleId::Sha256Finalize => {
                let build_fin = |all_pub: bool| -> Result<DeclaredFnSpec, String> {
                    let sname = if all_pub {
                        "Sha256::finalize@pub"
                    } else {
                        "Sha256::finalize"
                    };
                    let mut b = self.new_builder(sname, entry_rip, irq, budget, 0);
                    self.add_rdata(&mut b);
                    let (sret_ridx, sret_ptr) = b.add_dynamic_region_const_len(
                        RegionKind::BufferRw,
                        32,
                        self.buf_default(true),
                    );
                    let (self_ridx, self_ptr) = b.add_dynamic_region_const_len(
                        RegionKind::StackArgRo,
                        0x70,
                        self.buf_default(true),
                    );
                    let v_buf_len = b.alloc_scalar_var();
                    let c63 = b.dag.const_u64(63);
                    b.add_precond(Constraint::Ule {
                        a: v_buf_len,
                        b: c63,
                    });
                    b.set_entry_override_u64_node(self_ridx, 0x60, v_buf_len);
                    let sret_pr = if all_pub {
                        if self.m3_mode {
                            let c0 = b.dag.const_u64(0);
                            let c64 = b.dag.const_u64(64);
                            let c32 = b.dag.const_u64(32);
                            b.add_entry_pub_range(self_ridx, c0, c64);
                            b.add_entry_pub_range(self_ridx, c64, c32);
                            let v_total_bytes = b.alloc_scalar_var();
                            b.set_entry_override_u64_node(self_ridx, 0x68, v_total_bytes);
                        }
                        Some((b.dag.const_u64(0), b.region_len_node(sret_ridx)))
                    } else {
                        None
                    };
                    b.set_entry_reg_node(REG_RCX, sret_ptr);
                    b.set_entry_reg_node(REG_RDX, self_ptr);
                    if self.m3_mode {
                        b.preserve_nonvolatile_regs_smart((1 << 6) | (1 << 7));
                    } else {
                        b.preserve_nonvolatile_regs_for_code(cb, cd);
                    }
                    b.freeze_entry(rb, rd)?;
                    if let Some((c0, sret_len_n)) = sret_pr {
                        b.add_exit_pub_range(sret_ridx, c0, sret_len_n);
                    }
                    b.build(rb, rd)
                };
                if self.m3_mode {
                    let mut contract = BoundaryModuleContract::new(id, build_fin(true)?);
                    contract.alt_specs.push(build_fin(false)?);
                    Ok(contract)
                } else {
                    Ok(BoundaryModuleContract::new(id, build_fin(false)?))
                }
            }

            BoundaryModuleId::TlsEncryptRecord => {
                let mut b = self.new_builder("encrypt_tls13_record", entry_rip, irq, budget, 0x38);
                self.add_steady_state_regions(&mut b, entry_rip, false, false, &[])?;
                let (_, keys_ptr) = if self.m3_mode {
                    let (_, kp) = b.add_dynamic_region_const_len(
                        RegionKind::StackArgRo,
                        44,
                        RegionDefault::Secret,
                    );
                    let suite_base = b.dag.addr_offset(kp, 44);
                    let _ = b.add_derived_region_const_len(
                        suite_base,
                        RegionKind::StackArgRo,
                        2,
                        RegionDefault::PubUnknown,
                    );
                    (0u8, kp)
                } else {
                    b.add_dynamic_region_const_len(
                        RegionKind::StackArgRo,
                        std::mem::size_of::<uws_tls::TrafficKeys>() as u64,
                        self.traffic_keys_default(),
                    )
                };
                let v_seq = b.alloc_scalar_var();
                let v_ct = b.alloc_scalar_var();
                let v_pt_len = b.alloc_scalar_var();
                let c16384 = b.dag.const_u64(16384);
                let c22 = b.dag.const_u64(22);
                let c16640 = b.dag.const_u64(16640);
                b.add_precond(Constraint::Ule {
                    a: v_pt_len,
                    b: c16384,
                });
                let (_, pt_ptr) = b.add_dynamic_region_len_node(
                    RegionKind::StackArgRo,
                    v_pt_len,
                    self.buf_default(true),
                );
                let v_out_len = b.alloc_scalar_var();
                let pt_plus_22 = b.dag.alu_val(
                    Width::W64,
                    uws_x86_ct::isa::model::AluOp::Add,
                    v_pt_len,
                    c22,
                );
                b.add_precond(Constraint::NoOverflowAdd {
                    a: v_pt_len,
                    b: c22,
                });
                b.add_precond(Constraint::Ule {
                    a: pt_plus_22,
                    b: v_out_len,
                });
                b.add_precond(Constraint::Ule {
                    a: v_out_len,
                    b: c16640,
                });
                let (out_ridx, out_ptr) = b.add_dynamic_region_len_node(
                    RegionKind::BufferRw,
                    v_out_len,
                    RegionDefault::Secret,
                );
                b.set_entry_reg_node(REG_RCX, keys_ptr);
                b.set_entry_reg_node(REG_RDX, v_seq);
                b.set_entry_reg_u8_node(REG_R8, v_ct);
                b.set_entry_reg_node(REG_R9, pt_ptr);
                b.set_entry_stack_arg_node(0x20, v_pt_len);
                b.set_entry_stack_arg_node(0x28, out_ptr);
                b.set_entry_stack_arg_node(0x30, v_out_len);
                b.preserve_nonvolatile_regs_for_code(cb, cd);
                b.freeze_entry(rb, rd)?;
                b.set_exit_reg_node(REG_RAX, pt_plus_22);
                if self.m3_mode {
                    let c0 = b.exit_const_u64(0);
                    b.add_exit_pub_range(out_ridx, c0, pt_plus_22);
                }
                Ok(BoundaryModuleContract::new(id, b.build(rb, rd)?))
            }

            BoundaryModuleId::TlsDecryptRecord => {
                let build_dec = |out_cap: u64,
                                 const_rec_cap: Option<u64>,
                                 stack_keys: bool|
                 -> Result<DeclaredFnSpec, String> {
                    let sname = if stack_keys {
                        "decrypt_tls13_record_ct@16640_stack_keys"
                    } else {
                        match (out_cap, const_rec_cap) {
                            (2048, Some(_)) => "decrypt_tls13_record_ct@rx2048",
                            (2048, None) => "decrypt_tls13_record_ct",
                            (16640, Some(_)) => "decrypt_tls13_record_ct@rx16645",
                            _ => "decrypt_tls13_record_ct@16640",
                        }
                    };
                    let mut b = self.new_builder(sname, entry_rip, irq, budget, 0x38);
                    self.add_steady_state_regions(&mut b, entry_rip, false, false, &[])?;
                    let (sret_ridx, sret_ptr) = b.add_dynamic_region_const_len(
                        RegionKind::BufferRw,
                        24,
                        self.buf_default(true),
                    );
                    let (keys_ridx, keys_ptr) = if !stack_keys && self.m3_mode {
                        let (kr, kp) = b.add_dynamic_region_const_len(
                            RegionKind::StackArgRo,
                            44,
                            RegionDefault::Secret,
                        );
                        let suite_base = b.dag.addr_offset(kp, 44);
                        let _ = b.add_derived_region_const_len(
                            suite_base,
                            RegionKind::StackArgRo,
                            2,
                            RegionDefault::PubUnknown,
                        );
                        (kr, kp)
                    } else {
                        b.add_dynamic_region_const_len(
                            RegionKind::StackArgRo,
                            std::mem::size_of::<uws_tls::TrafficKeys>() as u64,
                            if stack_keys {
                                RegionDefault::Secret
                            } else {
                                self.traffic_keys_default()
                            },
                        )
                    };
                    let v_rec_len = b.alloc_scalar_var();
                    let max_rec = const_rec_cap.unwrap_or_else(|| (out_cap + 21).min(16645));
                    let c_max_rec = b.dag.const_u64(max_rec);
                    b.add_precond(Constraint::Ule {
                        a: v_rec_len,
                        b: c_max_rec,
                    });
                    let rec_rlen = if const_rec_cap.is_some() {
                        c_max_rec
                    } else {
                        v_rec_len
                    };
                    let (_, rec_ptr) = b.add_dynamic_region_len_node(
                        RegionKind::StackArgRo,
                        rec_rlen,
                        RegionDefault::PubUnknown,
                    );
                    let out_len_n = b.dag.const_u64(out_cap);
                    let (_, out_ptr) = b.add_dynamic_region_const_len(
                        RegionKind::BufferRw,
                        out_cap,
                        RegionDefault::Secret,
                    );
                    b.set_entry_reg_node(REG_RCX, sret_ptr);
                    b.set_entry_reg_node(REG_RDX, keys_ptr);
                    b.set_entry_reg_node(REG_R9, rec_ptr);
                    b.set_entry_stack_arg_node(0x20, v_rec_len);
                    b.set_entry_stack_arg_node(0x28, out_ptr);
                    b.set_entry_stack_arg_node(0x30, out_len_n);
                    b.preserve_nonvolatile_regs_for_code(cb, cd);
                    if stack_keys && self.m3_mode {
                        let v_cs = b.alloc_scalar_var();
                        b.set_entry_override_u16_node(keys_ridx, 44, v_cs);
                    }
                    b.freeze_entry(rb, rd)?;
                    b.set_sret_option_u8_usize_return(
                        sret_ridx,
                        out_len_n,
                        Some(out_cap.min(16623)),
                    );
                    if self.m3_mode {
                        let c0 = b.exit_const_u64(0);
                        let c24 = b.exit_const_u64(24);
                        b.add_exit_pub_range(sret_ridx, c0, c24);
                        b.add_alt_exit_pub_range(sret_ridx, c0, c24);
                    }
                    b.build(rb, rd)
                };
                let mut contract = BoundaryModuleContract::new(id, build_dec(2048, None, false)?);
                if self.m3_mode {
                    contract.alt_specs.push(build_dec(2048, Some(2048), false)?);
                }
                contract.alt_specs.push(build_dec(16640, None, false)?);
                if self.m3_mode {
                    contract
                        .alt_specs
                        .push(build_dec(16640, Some(16645), false)?);
                    contract.alt_specs.push(build_dec(16640, None, true)?);
                }
                Ok(contract)
            }

            _ => return Ok(None),
        };
        res.map(Some)
    }
}
