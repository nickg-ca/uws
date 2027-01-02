//! Kernel steady-state declared module contract table (`BoundaryContractTable::build_kernel_default`).

use std::collections::{HashMap, HashSet};

use uws_x86_ct::isa::model::Width;
use uws_x86_ct::symbolic::domain::{RegionDefault, RegionKind, RegionValInv, RegionValInvKind};

use super::super::secrecy_policy::{secrecy_global_region_specs, secrecy_rdata_region_specs};
use super::super::steady_state::{
    BOOT_SEED_BASE, BOOT_SEED_LEN, BUDDY_RX_CT_BASE, BUDDY_RX_CT_LEN, BUDDY_RX_PUB_BASE,
    BUDDY_RX_PUB_LEN, BUDDY_RX_SEC_BASE, BUDDY_RX_SEC_LEN, BUDDY_TX_CT_BASE, BUDDY_TX_CT_LEN,
    BUDDY_TX_PUB_BASE, BUDDY_TX_PUB_LEN, BUDDY_TX_SEC_BASE, BUDDY_TX_SEC_LEN, BUFFERS_RX_BYTES,
    BUFFERS_TX_BYTES, CONTENT_REF_LEN, CORE0_CTRL_READ_BASE, CORE0_CTRL_READ_LEN,
    CORE0_CTRL_WRITE_BASE, CORE0_CTRL_WRITE_LEN, MMIO_ISR_LEN, MMIO_LAPIC_BASE, MMIO_LAPIC_LEN,
    MMIO_NOTIFY_LEN, NIC_STRUCT_LEN, QUEUE_MEM_BYTES, StaticGlobalRegion, SteadyStatePlacement,
    find_content_blob_slice,
};
use uws_ct_dag::pe::PeSections;
use uws_ct_explorer::contracts::layout::ContractSpecBuilder;
use uws_ct_explorer::contracts::types::{
    BoundaryContractTable, BoundaryModuleContract, BoundaryModuleId, find_module_rip,
};

// ============================================================================
// Kernel Steady-State Declared Module Contract Table (All 19 Modules)
// ============================================================================

/// Shared kernel steady-state context used to construct declared `FnSpec`s for all 19 modules.
pub struct KernelContractEnv<'a> {
    pub m3_mode: bool,
    pub pod_vault_role: Option<u64>,
    pub rdata_parts: Vec<(RegionKind, u64, u64)>,
    pub pe: &'a PeSections,
    pub symbols: &'a [(u64, String)],
    pub globals: &'a [StaticGlobalRegion],
    pub func_static_refs: &'a HashMap<u64, HashSet<u64>>,
    pub isr_entry_rip: u64,
    pub placement: SteadyStatePlacement,
    pub stack_budgets: HashMap<u64, u32>,
    content_blob_vma: u64,
    content_blob_len: u64,
    content_count: u64,
}

impl<'a> KernelContractEnv<'a> {
    pub fn stack_budget(&self, id: BoundaryModuleId, entry_rip: u64) -> u32 {
        if id == BoundaryModuleId::IsrEoi {
            8
        } else {
            self.stack_budgets.get(&entry_rip).copied().unwrap_or(4096)
        }
    }

    pub fn new_builder(
        &self,
        name: impl Into<String>,
        entry_rip: u64,
        expected_irq_rip: Option<u64>,
        max_stack_bytes: u32,
        stack_arg_win_len: u64,
    ) -> ContractSpecBuilder {
        ContractSpecBuilder::new_with_mode(
            name,
            entry_rip,
            expected_irq_rip,
            self.placement.stack_top,
            max_stack_bytes,
            stack_arg_win_len,
            self.m3_mode,
        )
    }

    pub fn add_rdata(&self, b: &mut ContractSpecBuilder) {
        if self.m3_mode {
            b.add_rdata_regions_secrecy(&self.rdata_parts);
        } else {
            b.add_rdata_region(self.pe.rdata_base, self.pe.rdata.len() as u64);
        }
    }

    /// Add `.rdata` excluding `RegionKind::SecretRo` (`RAW_ORIGIN_VERIFY_TOKEN`), proving
    /// public-only modules cannot read static secret `.rdata`.
    pub fn add_rdata_public_only(&self, b: &mut ContractSpecBuilder) {
        if self.m3_mode {
            let pub_parts: Vec<(RegionKind, u64, u64)> = self
                .rdata_parts
                .iter()
                .copied()
                .filter(|(k, _, _)| *k != RegionKind::SecretRo)
                .collect();
            b.add_rdata_regions_secrecy(&pub_parts);
        } else {
            b.add_rdata_region(self.pe.rdata_base, self.pe.rdata.len() as u64);
        }
    }

    /// Add `.rdata` (excluding `SecretRo`) and strictly public static globals for
    /// non-crypto modules, rejecting any secret-bearing global (`LIVE_TLS_CFG`, `LIVE_NET`,
    /// `LIVE_NET.tls`, `LIVE_NET.head`, `RAW_ORIGIN_VERIFY_TOKEN`).
    pub fn add_public_only_regions(
        &self,
        b: &mut ContractSpecBuilder,
        entry_rip: u64,
        needs_nic: bool,
        needs_content: bool,
        allow_pub_globals: &[&str],
    ) -> Result<(), String> {
        for &gname in allow_pub_globals {
            if matches!(
                gname,
                "LIVE_TLS_CFG"
                    | "LIVE_DRBG"
                    | "LIVE_NET"
                    | "LIVE_NET.tls"
                    | "LIVE_NET.head"
                    | "RAW_ORIGIN_VERIFY_TOKEN"
            ) {
                return Err(format!(
                    "add_public_only_regions: forbidden secret global `{gname}`"
                ));
            }
        }
        if let Some(trans) = self.func_static_refs.get(&entry_rip) {
            for g in self.globals {
                if (g.name == "LIVE_TLS_CFG" || g.name == "LIVE_DRBG") && trans.contains(&g.base) {
                    return Err(format!(
                        "add_public_only_regions: function @ 0x{entry_rip:x} references `{}`",
                        g.name
                    ));
                }
            }
        }
        self.add_rdata_public_only(b);
        self.add_steady_state_regions_inner(
            b,
            entry_rip,
            needs_nic,
            needs_content,
            allow_pub_globals,
            true,
        )
    }

    /// Assert that `spec` is strictly `public_only`: every region at index `>= 1` has
    /// `kind != RegionKind::SecretRo`, is not `StridedSecretRanges`, and has
    /// `default_class == RegionDefault::PubUnknown` (unless its index is in
    /// `allow_out_buf_ridxs` as a write-only output buffer with an `exit_pub_range`).
    pub fn assert_public_only_spec(
        spec: &uws_ct_explorer::contracts::types::DeclaredFnSpec,
        allow_out_buf_ridxs: &[u8],
    ) -> Result<(), String> {
        for (idx, reg) in spec.regions.iter().enumerate() {
            if idx == 0
                || matches!(
                    reg.kind,
                    RegionKind::StackRetAddr { .. } | RegionKind::ImageRdata
                )
                || (idx == 2 && reg.kind == RegionKind::StackArgRo)
            {
                continue;
            }
            if reg.kind == RegionKind::SecretRo {
                return Err(format!(
                    "public_only spec `{}` has SecretRo region[{idx}]",
                    spec.name
                ));
            }
            match reg.default_class {
                RegionDefault::PubUnknown => {}
                RegionDefault::StridedSecretRanges { .. }
                | RegionDefault::StridedPubPrefix { .. } => {
                    return Err(format!(
                        "public_only spec `{}` has StridedSecret/PubPrefix region[{idx}]",
                        spec.name
                    ));
                }
                RegionDefault::Secret => {
                    let ridx = idx as u8;
                    if reg.kind != RegionKind::BufferRw || !allow_out_buf_ridxs.contains(&ridx) {
                        return Err(format!(
                            "public_only spec `{}` has Secret region[{idx}] ({:?}) without write-only out_buf allowance",
                            spec.name, reg.kind
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    pub fn buf_default(&self, secret_in_m3: bool) -> RegionDefault {
        if self.m3_mode && secret_in_m3 {
            RegionDefault::Secret
        } else {
            RegionDefault::PubUnknown
        }
    }

    /// Add `.rdata`, transitive `.data`/`.bss` globals, and optional `nic`/`content` steady-state
    /// regions + `RegionValInv`s + concrete `content` overrides onto `b`.
    pub fn add_steady_state_regions(
        &self,
        b: &mut ContractSpecBuilder,
        entry_rip: u64,
        needs_nic: bool,
        needs_content: bool,
        force_globals: &[&str],
    ) -> Result<(), String> {
        self.add_rdata(b);
        self.add_steady_state_regions_inner(
            b,
            entry_rip,
            needs_nic,
            needs_content,
            force_globals,
            false,
        )
    }

    fn add_steady_state_regions_inner(
        &self,
        b: &mut ContractSpecBuilder,
        entry_rip: u64,
        needs_nic: bool,
        needs_content: bool,
        force_globals: &[&str],
        exclude_secrets: bool,
    ) -> Result<(), String> {
        let trans = self.func_static_refs.get(&entry_rip);
        let mut rxq_ridx = None;
        let mut txq_ridx = None;
        let mut live_net_tcp_ridx = None;
        let force_live_net = !exclude_secrets && force_globals.contains(&"LIVE_NET");

        for g in self.globals {
            if exclude_secrets
                && matches!(
                    g.name,
                    "LIVE_TLS_CFG" | "LIVE_DRBG" | "LIVE_NET.tls" | "LIVE_NET.head"
                )
            {
                continue;
            }
            let include = force_globals.contains(&g.name)
                || (force_live_net
                    && matches!(g.name, "LIVE_NET.tls" | "LIVE_NET.tcp" | "LIVE_NET.meta"))
                || trans.is_some_and(|s| s.contains(&g.base))
                || (needs_nic
                    && matches!(
                        g.name,
                        "RX_QUEUE_MEM" | "TX_QUEUE_MEM" | "BUFFERS.rx" | "BUFFERS.tx"
                    ));
            if !include {
                continue;
            }
            if g.name == "POD_VAULT_SCRUB_ROLE" {
                if let Some(role) = self.pod_vault_role {
                    let ridx = b.add_static_region(
                        RegionKind::StackArgRo,
                        g.base,
                        g.len,
                        RegionDefault::PubUnknown,
                        false,
                        false,
                    );
                    b.set_entry_override_const_u64(ridx, 0, role);
                    continue;
                }
            }
            if self.m3_mode {
                let specs = secrecy_global_region_specs(g)?;
                for (base, len, def, is_sink, is_dma) in specs {
                    let ridx =
                        b.add_static_region(RegionKind::BufferRw, base, len, def, is_sink, is_dma);
                    if g.name == "RX_QUEUE_MEM" {
                        rxq_ridx = Some(ridx);
                    } else if g.name == "TX_QUEUE_MEM" {
                        txq_ridx = Some(ridx);
                    } else if g.name == "LIVE_NET.tcp" {
                        live_net_tcp_ridx = Some(ridx);
                    }
                }
            } else {
                let ridx = b.add_static_region(
                    RegionKind::BufferRw,
                    g.base,
                    g.len,
                    RegionDefault::PubUnknown,
                    g.is_sink,
                    g.is_dma,
                );
                if g.name == "RX_QUEUE_MEM" {
                    rxq_ridx = Some(ridx);
                } else if g.name == "TX_QUEUE_MEM" {
                    txq_ridx = Some(ridx);
                } else if g.name == "LIVE_NET.tcp" {
                    live_net_tcp_ridx = Some(ridx);
                }
            }
        }

        if trans.is_some_and(|s| s.contains(&MMIO_LAPIC_BASE)) {
            b.add_static_region(
                RegionKind::BufferRw,
                MMIO_LAPIC_BASE,
                MMIO_LAPIC_LEN,
                RegionDefault::PubUnknown,
                self.m3_mode,
                true,
            );
        }
        if trans.is_some_and(|s| s.contains(&BOOT_SEED_BASE)) {
            b.add_static_region(
                RegionKind::StackArgRo,
                BOOT_SEED_BASE,
                BOOT_SEED_LEN,
                RegionDefault::PubUnknown,
                false,
                false,
            );
        }
        if trans.is_some_and(|s| s.contains(&CORE0_CTRL_READ_BASE)) {
            b.add_static_region(
                RegionKind::StackArgRo,
                CORE0_CTRL_READ_BASE,
                CORE0_CTRL_READ_LEN,
                RegionDefault::PubUnknown,
                false,
                true,
            );
        }
        if trans.is_some_and(|s| s.contains(&CORE0_CTRL_WRITE_BASE)) {
            b.add_static_region(
                RegionKind::BufferRw,
                CORE0_CTRL_WRITE_BASE,
                CORE0_CTRL_WRITE_LEN,
                RegionDefault::PubUnknown,
                self.m3_mode,
                false,
            );
        }
        for (base, len, kind, is_sink, is_dma, is_secret) in [
            (
                BUDDY_TX_PUB_BASE,
                BUDDY_TX_PUB_LEN,
                RegionKind::BufferRw,
                true,
                false,
                false,
            ),
            (
                BUDDY_TX_SEC_BASE,
                BUDDY_TX_SEC_LEN,
                RegionKind::BufferRw,
                false,
                false,
                true,
            ),
            (
                BUDDY_TX_CT_BASE,
                BUDDY_TX_CT_LEN,
                RegionKind::BufferRw,
                true,
                false,
                false,
            ),
            (
                BUDDY_RX_PUB_BASE,
                BUDDY_RX_PUB_LEN,
                RegionKind::StackArgRo,
                false,
                true,
                false,
            ),
            (
                BUDDY_RX_SEC_BASE,
                BUDDY_RX_SEC_LEN,
                RegionKind::StackArgRo,
                false,
                false,
                true,
            ),
            (
                BUDDY_RX_CT_BASE,
                BUDDY_RX_CT_LEN,
                RegionKind::StackArgRo,
                false,
                true,
                false,
            ),
        ] {
            if exclude_secrets && is_secret {
                continue;
            }
            if trans.is_some_and(|s| s.contains(&base)) {
                b.add_static_region(
                    kind,
                    base,
                    len,
                    self.buf_default(is_secret),
                    self.m3_mode && is_sink,
                    is_dma,
                );
            }
        }

        if needs_nic {
            let mmio_ridx = b.add_static_region(
                RegionKind::BufferRw,
                self.placement.mmio_notify_base,
                MMIO_NOTIFY_LEN,
                RegionDefault::PubUnknown,
                self.m3_mode,
                false,
            );
            let mmio_isr_ridx = b.add_static_region(
                RegionKind::StackArgRo,
                self.placement.mmio_isr_base,
                MMIO_ISR_LEN,
                RegionDefault::PubUnknown,
                false,
                false,
            );
            // Partition `VirtioNet` (`[placement.nic_base, +0x178)`) into immutable `StackArgRo`
            // descriptor/pointer regions and mutable `BufferRw` ring-index regions so every
            // `PtrInRegion` invariant lives on a read-only region and composes across all calls
            // under frozen `crates/x86-ct::cert::check_call_region_invs_exec`!
            let nic_ro_hdr = b.add_static_region(
                RegionKind::StackArgRo,
                self.placement.nic_base,
                0x58,
                RegionDefault::PubUnknown,
                false,
                false,
            );
            let _nic_rw_rxq = b.add_static_region(
                RegionKind::BufferRw,
                self.placement.nic_base + 0x58,
                0x08,
                RegionDefault::PubUnknown,
                false,
                false,
            );
            let nic_ro_txq = b.add_static_region(
                RegionKind::StackArgRo,
                self.placement.nic_base + 0x60,
                0x20,
                RegionDefault::PubUnknown,
                false,
                false,
            );
            let _nic_rw_txq = b.add_static_region(
                RegionKind::BufferRw,
                self.placement.nic_base + 0x80,
                NIC_STRUCT_LEN - 0x80,
                RegionDefault::PubUnknown,
                false,
                false,
            );
            let mmio_rem_c = b.dag.const_u64(MMIO_NOTIFY_LEN);
            let mmio_isr_rem_c = b.dag.const_u64(MMIO_ISR_LEN);
            let q_rem_c = b.dag.const_u64(QUEUE_MEM_BYTES);
            let mk_wr = |ridx: u8, off: u32, w: Width, lo: u64, hi: u64| RegionValInv {
                region_idx: ridx,
                start_off: off,
                end_off: off + (w.byte_len() as u32),
                stride: w.byte_len() as u32,
                field_off: 0,
                kind: RegionValInvKind::WordRange { width: w, lo, hi },
            };
            let mk_ptr = |ridx: u8, off: u32, target_region: u8, min_rem_len: u64, c_node: u16| {
                RegionValInv {
                    region_idx: ridx,
                    start_off: off,
                    end_off: off + 8,
                    stride: 8,
                    field_off: 0,
                    kind: RegionValInvKind::PtrInRegion {
                        target_region,
                        min_rem_len,
                        min_rem_const_node: c_node,
                        target_len_bound_step: 0,
                    },
                }
            };
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x04, Width::W16, 0, 4094));
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x06, Width::W16, 0, 4094));
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x08, Width::W32, 0, 4096));
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x0e, Width::W16, 0, 4095));
            b.add_region_inv(mk_ptr(
                nic_ro_hdr,
                0x10,
                mmio_ridx,
                MMIO_NOTIFY_LEN,
                mmio_rem_c,
            ));
            b.add_region_inv(mk_ptr(
                nic_ro_hdr,
                0x18,
                mmio_isr_ridx,
                MMIO_ISR_LEN,
                mmio_isr_rem_c,
            ));
            b.add_region_inv(mk_wr(
                nic_ro_hdr,
                0x20,
                Width::W64,
                0,
                u64::MAX - BUFFERS_RX_BYTES,
            ));
            b.add_region_inv(mk_wr(
                nic_ro_hdr,
                0x28,
                Width::W64,
                0,
                u64::MAX - BUFFERS_TX_BYTES,
            ));
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x30, Width::W64, 10, 12));
            if let Some(rxq) = rxq_ridx {
                b.add_region_inv(mk_ptr(nic_ro_hdr, 0x38, rxq, QUEUE_MEM_BYTES, q_rem_c));
            }
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x40, Width::W64, 1, 4096));
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x40, Width::W32, 1, 4096));
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x48, Width::W64, 0, 65536));
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x48, Width::W32, 0, 65536));
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x50, Width::W64, 0, 81920));
            b.add_region_inv(mk_wr(nic_ro_hdr, 0x50, Width::W32, 0, 81920));
            if let Some(txq) = txq_ridx {
                b.add_region_inv(mk_ptr(nic_ro_txq, 0x00, txq, QUEUE_MEM_BYTES, q_rem_c));
            }
            b.add_region_inv(mk_wr(nic_ro_txq, 0x08, Width::W64, 1, 4096));
            b.add_region_inv(mk_wr(nic_ro_txq, 0x08, Width::W32, 1, 4096));
            b.add_region_inv(mk_wr(nic_ro_txq, 0x10, Width::W64, 0, 65536));
            b.add_region_inv(mk_wr(nic_ro_txq, 0x10, Width::W32, 0, 65536));
            b.add_region_inv(mk_wr(nic_ro_txq, 0x18, Width::W64, 0, 81920));
            b.add_region_inv(mk_wr(nic_ro_txq, 0x18, Width::W32, 0, 81920));
        }

        if needs_content {
            let content_ridx = b.add_static_region(
                RegionKind::StackArgRo,
                self.placement.content_base,
                CONTENT_REF_LEN,
                RegionDefault::PubUnknown,
                false,
                false,
            );
            b.set_entry_override_const_u64(content_ridx, 0, self.content_blob_vma);
            b.set_entry_override_const_u64(content_ridx, 8, self.content_blob_len);
            b.set_entry_override_const_u64(content_ridx, 16, self.content_count);
        }

        if let Some(ln) = live_net_tcp_ridx {
            b.add_region_inv(RegionValInv {
                region_idx: ln,
                start_off: 0x4000,
                end_off: 0x4008,
                stride: 8,
                field_off: 0,
                kind: RegionValInvKind::WordRange {
                    width: Width::W64,
                    lo: 0,
                    hi: 16384,
                },
            });
            b.add_region_inv(RegionValInv {
                region_idx: ln,
                start_off: 0x8200,
                end_off: 0x8208,
                stride: 8,
                field_off: 0,
                kind: RegionValInvKind::WordRange {
                    width: Width::W64,
                    lo: 0,
                    hi: 16384,
                },
            });
        }
        Ok(())
    }

    pub fn live_tls_cfg_region(&self) -> Result<(u64, u64), String> {
        self.globals
            .iter()
            .find(|g| g.name == "LIVE_TLS_CFG")
            .map(|g| (g.base, g.len))
            .ok_or_else(|| "missing LIVE_TLS_CFG global".to_string())
    }

    pub fn live_tls_cfg_base(&self) -> Result<u64, String> {
        self.live_tls_cfg_region().map(|(base, _)| base)
    }

    fn build_module_contract(
        &self,
        id: BoundaryModuleId,
        entry_rip: u64,
        reg: &super::contract_dsl::SourceContractRegistry,
    ) -> Result<BoundaryModuleContract, String> {
        if let Some(c) = self.build_special_contract(id, entry_rip)? {
            return Ok(c);
        }
        if let Some(decl) = reg.by_id.get(&id) {
            return self.build_dsl_contract(decl, entry_rip);
        }
        Err(format!(
            "no declared contract or @ct_contract annotation registered for `{}`",
            id.name()
        ))
    }
}

/// Build the declared M2 contract table for all steady-state kernel modules present as
/// standalone symbols in `symbols` (gracefully skipping any modules currently inlined by LLVM).
pub fn build_for_kernel(
    pe: &PeSections,
    symbols: &[(u64, String)],
    globals: &[StaticGlobalRegion],
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_entry_rip: u64,
    placement: SteadyStatePlacement,
) -> Result<BoundaryContractTable, String> {
    build_for_kernel_with_mode(
        pe,
        symbols,
        globals,
        func_static_refs,
        isr_entry_rip,
        placement,
        false,
    )
}

/// Build the declared M3 steady-state contract table (Secret stack/buffers + split `.rdata` +
/// strided `LIVE_TLS_CFG`/`LIVE_NET`/`LIVE_RENEWAL` + sink `BUFFERS.tx`/`TX_QUEUE_MEM` + RP exits).
pub fn build_for_kernel_secrecy(
    pe: &PeSections,
    symbols: &[(u64, String)],
    globals: &[StaticGlobalRegion],
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_entry_rip: u64,
    placement: SteadyStatePlacement,
) -> Result<BoundaryContractTable, String> {
    build_for_kernel_with_mode(
        pe,
        symbols,
        globals,
        func_static_refs,
        isr_entry_rip,
        placement,
        true,
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecrecyModuleReachability {
    InM3 { rip: u64 },
    BootOnly { rip: u64 },
    NotPresentInBinary,
}

/// Compute each module's `in_m3` reachability from the binary (`serve_loop` call graph + `IsrEoi`)
/// and fail closed if any module's declared `in_secrecy_steady_state()` disagrees.
pub fn compute_and_verify_secrecy_reachability(
    symbols: &[(u64, String)],
    serve_loop_reachable: &HashMap<u64, HashSet<u64>>,
    all_ids: &[BoundaryModuleId],
) -> Result<HashMap<BoundaryModuleId, SecrecyModuleReachability>, String> {
    let mut map = HashMap::with_capacity(all_ids.len());
    let mut mismatches = Vec::new();
    for &id in all_ids {
        let (reach, computed_in_m3) = match find_module_rip(symbols, id.fn_suffix()) {
            Some(rip) => {
                if id == BoundaryModuleId::IsrEoi || serve_loop_reachable.contains_key(&rip) {
                    (SecrecyModuleReachability::InM3 { rip }, Some(true))
                } else {
                    (SecrecyModuleReachability::BootOnly { rip }, Some(false))
                }
            }
            None => (SecrecyModuleReachability::NotPresentInBinary, None),
        };
        if let Some(computed) = computed_in_m3 {
            let declared = id.in_secrecy_steady_state();
            if declared != computed {
                mismatches.push(format!(
                    "  - {} (suffix=`{}`): declared in_m3={declared}, computed={computed} ({reach:?})",
                    id.name(),
                    id.fn_suffix()
                ));
            }
        }
        map.insert(id, reach);
    }
    if !mismatches.is_empty() {
        return Err(format!(
            "M3 reachability declared-vs-computed mismatch ({} module(s)):\n{}",
            mismatches.len(),
            mismatches.join("\n")
        ));
    }
    Ok(map)
}

/// Build a declared M2 or M3 contract table rooted at an explicit symbol `root_sym`.
///
/// When `only_reachable_from_root` is `true` (used by `--features pod-vault` dual roots
/// `frontend_serve_loop` and `pod_vault_worker_loop`), only boundary contracts reachable
/// from `root_sym` (present in `func_static_refs`, plus `IsrEoi`) are built. In `m3_mode`,
/// every reachable contract must declare `in_secrecy_steady_state() == true`.
#[allow(clippy::too_many_arguments)]
pub fn build_for_kernel_with_root(
    pe: &PeSections,
    symbols: &[(u64, String)],
    globals: &[StaticGlobalRegion],
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_entry_rip: u64,
    placement: SteadyStatePlacement,
    m3_mode: bool,
    root_sym: &str,
    only_reachable_from_root: bool,
) -> Result<BoundaryContractTable, String> {
    placement.validate_disjoint_with_image(pe, globals)?;
    let (content_blob_vma, content_blob_len) = find_content_blob_slice(pe, symbols)?;
    let off = (content_blob_vma - pe.rdata_base) as usize;
    let content_count: u64 = if off + 12 <= pe.rdata.len() {
        u32::from_le_bytes([
            pe.rdata[off + 8],
            pe.rdata[off + 9],
            pe.rdata[off + 10],
            pe.rdata[off + 11],
        ]) as u64
    } else {
        0
    };
    let rdata_parts = if m3_mode {
        secrecy_rdata_region_specs(pe, symbols)?
    } else {
        Vec::new()
    };
    let reg = super::contract_dsl::load_source_contracts()?;
    let all_ids = uws_ct_explorer::contracts::types::all_module_ids();
    let root_rip = find_module_rip(symbols, root_sym)
        .ok_or_else(|| format!("missing `{root_sym}` symbol for bottom-up stack budgets"))?;
    let reach = if !only_reachable_from_root && m3_mode && !func_static_refs.is_empty() {
        Some(compute_and_verify_secrecy_reachability(
            symbols,
            func_static_refs,
            &all_ids,
        )?)
    } else {
        None
    };
    let mut selected_ids: Vec<(BoundaryModuleId, u64)> = Vec::new();
    let mut boundary_rips: HashSet<u64> = HashSet::new();
    for &id in &all_ids {
        if only_reachable_from_root {
            if let Some(rip) = find_module_rip(symbols, id.fn_suffix()) {
                if id == BoundaryModuleId::IsrEoi || func_static_refs.contains_key(&rip) {
                    if m3_mode
                        && !id.in_secrecy_steady_state()
                        && id != BoundaryModuleId::ArchIdleWait
                    {
                        return Err(format!(
                            "pod-vault M3 reachability mismatch for root `{root_sym}`: `{}` (suffix=`{}`) is reachable but declared in_m3=false",
                            id.name(),
                            id.fn_suffix()
                        ));
                    }
                    boundary_rips.insert(rip);
                    selected_ids.push((id, rip));
                }
            }
        } else if let Some(ref reach_map) = reach {
            if let Some(SecrecyModuleReachability::InM3 { rip }) = reach_map.get(&id) {
                boundary_rips.insert(*rip);
                selected_ids.push((id, *rip));
            }
        } else if m3_mode && !id.in_secrecy_steady_state() {
            continue;
        } else if let Some(rip) = find_module_rip(symbols, id.fn_suffix()) {
            boundary_rips.insert(rip);
            selected_ids.push((id, rip));
        }
    }
    let stack_budgets = super::stack_budgets::compute_bottom_up_stack_budgets(
        pe,
        symbols,
        &boundary_rips,
        root_rip,
    )?;
    let pod_vault_role = if only_reachable_from_root {
        match root_sym {
            "frontend_serve_loop" => Some(1u64),
            "pod_vault_worker_loop" => Some(2u64),
            _ => None,
        }
    } else {
        None
    };
    let env = KernelContractEnv {
        m3_mode,
        pod_vault_role,
        rdata_parts,
        pe,
        symbols,
        globals,
        func_static_refs,
        isr_entry_rip,
        placement,
        stack_budgets,
        content_blob_vma,
        content_blob_len,
        content_count,
    };
    let mut table = BoundaryContractTable::with_placement(placement);
    table.m3_mode = m3_mode;
    for (id, rip) in selected_ids {
        let contract = env.build_module_contract(id, rip, reg)?;
        table.insert(contract);
    }
    Ok(table)
}

fn build_for_kernel_with_mode(
    pe: &PeSections,
    symbols: &[(u64, String)],
    globals: &[StaticGlobalRegion],
    func_static_refs: &HashMap<u64, HashSet<u64>>,
    isr_entry_rip: u64,
    placement: SteadyStatePlacement,
    m3_mode: bool,
) -> Result<BoundaryContractTable, String> {
    let root_sym = if m3_mode { "serve_loop" } else { "run_network" };
    build_for_kernel_with_root(
        pe,
        symbols,
        globals,
        func_static_refs,
        isr_entry_rip,
        placement,
        m3_mode,
        root_sym,
        false,
    )
}

/// Load all source-declared `@ct_contract` annotations and return all known `BoundaryModuleId`s
/// (built-in + dynamically registered `Source(u16)`).
pub fn load_all_module_ids() -> Result<Vec<BoundaryModuleId>, String> {
    let _ = super::contract_dsl::load_source_contracts()?;
    Ok(uws_ct_explorer::contracts::types::all_module_ids())
}
