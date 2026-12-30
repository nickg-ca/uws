//! Positive and fail-closed negative tests for Milestone M3-B policy gates
//! (`crates/ct-contracts/src/m3_policy.rs`): static secrets (`§5`), TX sinks (`§4.1`),
//! steady-state `RP-1..RP-8` declassification sites (`§6`; `RP-9`/`RP-10` cover boot-phase
//! policy only), and `.reloc` non-overlap.

use uws_x86_ct::isa::model::{ReleaseId, ReleaseValSource, ReleaseWhat, Width};
use uws_x86_ct::symbolic::domain::{AbsByte, RegionDefault, RegionKind, SymNode, TrackedMemByte};

use uws_ct_contracts::secrecy_policy::{
    EXPECTED_TOTAL_SECRET_BYTES, LIVE_NET_TLS_CONN_STRIDE, M3_RELEASE_POINTS, M3_SECRET_FIELDS,
    M3_SINK_REGIONS, ResolvedReleasePoint, build_secrecy_steady_state_layout,
    compute_layout_secret_intervals, enforce_secrecy_policy_gate, print_secrecy_policy_tables,
    resolve_secrecy_release_points,
};
use uws_ct_contracts::steady_state::{
    BUFFERS_TX_BYTES, SteadyStatePlacement, collect_steady_state_globals,
};
use uws_ct_dag::dag::REG_RAX;
use uws_ct_dag::pe::find_origin_verify_token_vma;
use uws_ct_explorer::explorer::OwnedSteadyStateLayout;
mod common;
use common::{TEST_SENTINEL_RIP, load_built_kernel};
use uws_ct_dag::pe::PeSections;

fn load_real_m3_fixture() -> (
    PeSections,
    Vec<(u64, String)>,
    OwnedSteadyStateLayout,
    Vec<ResolvedReleasePoint>,
) {
    let (pe, symbols) = load_built_kernel();
    let placement = SteadyStatePlacement::from_kernel_map(&symbols)
        .expect("SteadyStatePlacement::from_kernel_map");
    let layout = build_secrecy_steady_state_layout(&pe, &symbols, TEST_SENTINEL_RIP, placement)
        .expect("build_secrecy_steady_state_layout");
    let rps =
        resolve_secrecy_release_points(&pe, &symbols).expect("resolve_secrecy_release_points");
    (pe, symbols, layout, rps)
}

fn eval_const(layout: &OwnedSteadyStateLayout, node: u16) -> u64 {
    match layout.func_nodes[node as usize] {
        SymNode::Const(v) => v,
        ref other => panic!("expected SymNode::Const at {node}, got {other:?}"),
    }
}

fn find_region_idx(layout: &OwnedSteadyStateLayout, base: u64, len: u64) -> usize {
    layout
        .regions
        .iter()
        .position(|r| {
            eval_const(layout, r.base_node) == base && eval_const(layout, r.len_node) == len
        })
        .unwrap_or_else(|| panic!("missing region [{base:#x}..{:#x})", base + len))
}

#[test]
fn m3_policy_positive_real_kernel() {
    let (pe, symbols, layout, rps) = load_real_m3_fixture();
    enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps).expect("M3-B gate should pass");
    print_secrecy_policy_tables(&pe, &symbols, &layout, &rps).expect("print_secrecy_policy_tables");

    assert_eq!(M3_SECRET_FIELDS.len(), 20);
    assert_eq!(M3_SINK_REGIONS.len(), 8);
    assert_eq!(rps.len(), 27);
    assert!(
        rps.iter().any(|r| {
            r.symbol == "p384_ecdsa_sign_raw"
                && r.spec.id == ReleaseId::Rp5
                && matches!(r.spec.what, ReleaseWhat::MemSlice { .. })
                && r.max_bytes == 48
        }),
        "missing RP-5 signature slice row"
    );
    assert_eq!(
        M3_RELEASE_POINTS
            .iter()
            .map(|p| p.expected_count)
            .sum::<usize>(),
        rps.len()
    );

    let sec = compute_layout_secret_intervals(&layout).expect("secret intervals");
    let total_bytes: u64 = sec.iter().map(|&(lo, hi)| hi - lo).sum();
    assert_eq!(total_bytes, EXPECTED_TOTAL_SECRET_BYTES);

    assert_eq!(layout.regions[0].kind, RegionKind::StackFrame);
    assert_eq!(layout.regions[0].default_class, RegionDefault::Secret);
    assert!(!layout.regions[0].is_sink);
    assert!(!layout.regions[0].is_dma);
    assert!(
        !layout.entry_overrides.iter().any(|ov| ov.region_idx == 0),
        "region 0 StackFrame must have zero entry_overrides"
    );

    let contract_path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/hardware-contract.md"
    );
    let contract_doc = std::fs::read_to_string(contract_path)
        .unwrap_or_else(|e| panic!("failed to read {contract_path}: {e}"));
    for pol in M3_RELEASE_POINTS {
        let clause = pol.contract_ref.strip_prefix("§6 ").unwrap_or_else(|| {
            panic!(
                "invalid contract_ref on {}: {}",
                pol.symbol, pol.contract_ref
            )
        });
        assert!(
            contract_doc.contains(clause),
            "docs/hardware-contract.md missing §6 clause `{clause}` referenced by `{}`",
            pol.symbol
        );
    }
    for rp in &rps {
        let clause = rp
            .contract_ref
            .strip_prefix("§6 ")
            .unwrap_or_else(|| panic!("invalid resolved contract_ref: {}", rp.contract_ref));
        assert!(contract_doc.contains(clause));
    }

    // Every steady-state ReleaseId Rp1..=Rp8 must be covered in `serve_loop`
    // (`RP-9`/`RP-10` are boot-phase policy only, not steady-state release points).
    for id in [
        ReleaseId::Rp1,
        ReleaseId::Rp2,
        ReleaseId::Rp3,
        ReleaseId::Rp4,
        ReleaseId::Rp5,
        ReleaseId::Rp6,
        ReleaseId::Rp7,
        ReleaseId::Rp8,
    ] {
        assert!(
            rps.iter().any(|r| r.spec.id == id),
            "missing coverage for {id:?}"
        );
    }
}

#[test]
fn m3_policy_negative_secret_fields_marked_public() {
    let (pe, symbols, base_layout, rps) = load_real_m3_fixture();
    let globals = collect_steady_state_globals(&symbols).unwrap();
    let tok_vma = find_origin_verify_token_vma(&pe, &symbols).unwrap();
    let find_g = |name: &str| globals.iter().find(|g| g.name == name).unwrap();

    // 1. Mark RAW_ORIGIN_VERIFY_TOKEN public (`ImageRdata`).
    {
        let mut l = base_layout.clone();
        let idx = find_region_idx(&l, tok_vma, 64);
        l.regions[idx].kind = RegionKind::ImageRdata;
        let err = enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).unwrap_err();
        assert!(err.contains("SecretRo"), "unexpected err: {err}");
    }

    // 2. Drop `ticket_key` in `LIVE_TLS_CFG`.
    {
        let mut l = base_layout.clone();
        let g = find_g("LIVE_TLS_CFG");
        let idx = find_region_idx(&l, g.base, g.len);
        let RegionDefault::StridedSecretRanges {
            stride, mut ranges, ..
        } = l.regions[idx].default_class
        else {
            panic!("expected StridedSecretRanges on LIVE_TLS_CFG");
        };
        // Drop slot r2 (ticket_key) by replacing with r3 and reducing count to 3.
        ranges.r2 = ranges.r3;
        l.regions[idx].default_class = RegionDefault::StridedSecretRanges {
            stride,
            num_ranges: 3,
            ranges,
        };
        let err = enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).unwrap_err();
        assert!(
            err.contains("secret byte-interval mismatch"),
            "unexpected err: {err}"
        );
    }

    // 3. Narrow `[0x2000..0x2070)` -> `[0x2000..0x2060)` (drops last 16B of `vault.cert_priv` in `LIVE_TLS_CFG`).
    {
        let mut l = base_layout.clone();
        let g = find_g("LIVE_TLS_CFG");
        let idx = find_region_idx(&l, g.base, g.len);
        let RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            mut ranges,
        } = l.regions[idx].default_class
        else {
            panic!();
        };
        ranges.r0.end = 0x2060;
        l.regions[idx].default_class = RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            ranges,
        };
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }

    // 4. Mark `LIVE_NET.head` (`isn_secret`) public.
    {
        let mut l = base_layout.clone();
        let g = find_g("LIVE_NET.tls");
        let idx = find_region_idx(&l, g.base, 0x68);
        l.regions[idx].default_class = RegionDefault::PubUnknown;
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }

    // 5. Mark `LIVE_NET.tls[i].http_req_buf` or `origin_verify_token_buf` public.
    {
        let mut l = base_layout.clone();
        let g = find_g("LIVE_NET.tls");
        let idx = find_region_idx(&l, g.base + 0x68, 128 * (LIVE_NET_TLS_CONN_STRIDE as u64));
        let RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            mut ranges,
        } = l.regions[idx].default_class
        else {
            panic!();
        };
        // Mark `http_req_buf` (`16,384 B` at start of `r0`) public while keeping the rest secret.
        ranges.r0.start += 16384;
        l.regions[idx].default_class = RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            ranges,
        };
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());

        let mut l2 = base_layout.clone();
        let RegionDefault::StridedSecretRanges {
            stride: s2,
            num_ranges: n2,
            ranges: mut r2,
        } = l2.regions[idx].default_class
        else {
            panic!();
        };
        // Punch a 64-byte public hole over `origin_verify_token_buf` right after `http_req_buf`.
        assert_eq!(n2, 4);
        let orig_r0_end = r2.r0.end;
        let http_end = r2.r0.start + 16384;
        r2.r4 = r2.r3;
        r2.r3 = r2.r2;
        r2.r2 = r2.r1;
        r2.r0.end = http_end;
        r2.r1.start = http_end + 64;
        r2.r1.end = orig_r0_end;
        l2.regions[idx].default_class = RegionDefault::StridedSecretRanges {
            stride: s2,
            num_ranges: 5,
            ranges: r2,
        };
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l2, &rps).is_err());
    }

    // 6. Drop `LIVE_NET.tls[i].keys.s_ap_keys` (last range).
    {
        let mut l = base_layout.clone();
        let g = find_g("LIVE_NET.tls");
        let idx = find_region_idx(&l, g.base + 0x68, 128 * (LIVE_NET_TLS_CONN_STRIDE as u64));
        let RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            ranges,
        } = l.regions[idx].default_class
        else {
            panic!();
        };
        assert!(num_ranges >= 2);
        l.regions[idx].default_class = RegionDefault::StridedSecretRanges {
            stride,
            num_ranges: num_ranges - 1,
            ranges,
        };
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }

    // 7. Shift offset by +1 byte (`origin_verify_token_buf` `[0x2801..0x2841)`).
    {
        let mut l = base_layout.clone();
        let g = find_g("LIVE_NET.tls");
        let idx = find_region_idx(&l, g.base + 0x68, 128 * (LIVE_NET_TLS_CONN_STRIDE as u64));
        let RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            mut ranges,
        } = l.regions[idx].default_class
        else {
            panic!();
        };
        ranges.r1.start += 1;
        ranges.r1.end += 1;
        l.regions[idx].default_class = RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            ranges,
        };
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }

    // 8. Truncate `LIVE_NET.tls` pool from 128 slots to 127 slots.
    {
        let mut l = base_layout.clone();
        let g = find_g("LIVE_NET.tls");
        let idx = find_region_idx(&l, g.base + 0x68, 128 * (LIVE_NET_TLS_CONN_STRIDE as u64));
        let short_len = 127 * (LIVE_NET_TLS_CONN_STRIDE as u64);
        let new_node = l.func_nodes.len() as u16;
        l.func_nodes.push(SymNode::Const(short_len));
        l.regions[idx].len_node = new_node;
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }

    // 10. Public `TrackedMemByte` override punching a 1-byte hole in `LIVE_TLS_CFG.mlkem_encaps_m`.
    {
        let mut l = base_layout.clone();
        let g = find_g("LIVE_TLS_CFG");
        let idx = find_region_idx(&l, g.base, g.len) as u8;
        l.entry_overrides.push(TrackedMemByte {
            region_idx: idx,
            off: 0x2020,
            val: AbsByte::Const(0),
        });
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }

    // 11. Extra public region (`EPHEMERAL_RNG_COUNTER`) marked `Secret`.
    {
        let mut l = base_layout.clone();
        let g = find_g("EPHEMERAL_RNG_COUNTER");
        let idx = find_region_idx(&l, g.base, g.len);
        l.regions[idx].default_class = RegionDefault::Secret;
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }

    // 12. Region 0 (`StackFrame`) downgraded from `Secret` to `PubUnknown`.
    {
        let mut l = base_layout.clone();
        l.regions[0].default_class = RegionDefault::PubUnknown;
        let err = enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).unwrap_err();
        assert!(err.contains("StackFrame"), "unexpected err: {err}");
    }

    // 13. Public `entry_override` added to region 0 (`StackFrame`).
    {
        let mut l = base_layout;
        l.entry_overrides.push(TrackedMemByte {
            region_idx: 0,
            off: 0,
            val: AbsByte::Const(0),
        });
        let err = enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).unwrap_err();
        assert!(err.contains("StackFrame"), "unexpected err: {err}");
    }
}

#[test]
fn m3_policy_negative_sinks() {
    let (pe, symbols, base_layout, rps) = load_real_m3_fixture();
    let globals = collect_steady_state_globals(&symbols).unwrap();
    let find_g = |name: &str| globals.iter().find(|g| g.name == name).unwrap();

    // 1. Clear `is_sink` on `BUFFERS.tx`.
    {
        let mut l = base_layout.clone();
        let g = find_g("BUFFERS.tx");
        let idx = find_region_idx(&l, g.base, g.len);
        l.regions[idx].is_sink = false;
        let err = enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).unwrap_err();
        assert!(err.contains("sink region count"), "unexpected err: {err}");
    }

    // 2. Clear `is_sink` on `TX_QUEUE_MEM`.
    {
        let mut l = base_layout.clone();
        let g = find_g("TX_QUEUE_MEM");
        let idx = find_region_idx(&l, g.base, g.len);
        l.regions[idx].is_sink = false;
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }

    // 2b. Clear `is_sink` on `MMIO_NOTIFY`.
    {
        let mut l = base_layout.clone();
        let idx = find_region_idx(
            &l,
            uws_ct_dag::pe::MMIO_NOTIFY_BASE,
            uws_ct_contracts::steady_state::MMIO_NOTIFY_LEN,
        );
        l.regions[idx].is_sink = false;
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }

    // 3. Truncate `BUFFERS.tx` length (`2048 -> 1024`).
    {
        let mut l = base_layout.clone();
        let g = find_g("BUFFERS.tx");
        let idx = find_region_idx(&l, g.base, BUFFERS_TX_BYTES);
        let new_node = l.func_nodes.len() as u16;
        l.func_nodes.push(SymNode::Const(BUFFERS_TX_BYTES / 2));
        l.regions[idx].len_node = new_node;
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }

    // 4. Clear `is_dma` on `TX_QUEUE_MEM`.
    {
        let mut l = base_layout.clone();
        let g = find_g("TX_QUEUE_MEM");
        let idx = find_region_idx(&l, g.base, g.len);
        l.regions[idx].is_dma = false;
        let err = enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).unwrap_err();
        assert!(err.contains("is_dma"), "unexpected err: {err}");
    }

    // 5. Extra sink (`BUFFERS.rx` marked `is_sink = true`).
    {
        let mut l = base_layout;
        let g = find_g("BUFFERS.rx");
        let idx = find_region_idx(&l, g.base, g.len);
        l.regions[idx].is_sink = true;
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &l, &rps).is_err());
    }
}

#[test]
fn m3_policy_negative_release_points_and_relocs() {
    let (pe, symbols, layout, base_rps) = load_real_m3_fixture();

    // 1. Extra RP inserted at an arbitrary code RIP.
    {
        let mut rps = base_rps.clone();
        let mut extra = rps[0].clone();
        extra.spec.rip = pe.code_base + 0x10;
        rps.push(extra);
        let err = enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps).unwrap_err();
        assert!(
            err.contains("extra or missing release point"),
            "unexpected err: {err}"
        );
    }

    // 2. Extra RP pretending to release output from a secret `hardware_entropy_32` call.
    {
        let mut rps = base_rps.clone();
        let drain_vma = symbols
            .iter()
            .find(|(_, n)| n.contains("15drain_rx_and_tx"))
            .unwrap()
            .0;
        let mut extra = rps
            .iter()
            .find(|r| r.spec.id == ReleaseId::Rp8)
            .unwrap()
            .clone();
        // Offset within `drain_rx_and_tx` prior to the `uws-srnd` call (`uws-x255` site).
        extra.spec.rip = drain_vma + 0xf6 + 5;
        rps.push(extra);
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps).is_err());
    }

    // 3. Missing RP: removing at least one site from each steady-state RP-1..RP-8 must fail
    //    (`RP-9`/`RP-10` are boot-phase policy only).
    for id in [
        ReleaseId::Rp1,
        ReleaseId::Rp2,
        ReleaseId::Rp3,
        ReleaseId::Rp4,
        ReleaseId::Rp5,
        ReleaseId::Rp6,
        ReleaseId::Rp7,
        ReleaseId::Rp8,
    ] {
        let mut rps = base_rps.clone();
        let pos = rps.iter().position(|r| r.spec.id == id).unwrap();
        rps.remove(pos);
        assert!(
            enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps).is_err(),
            "removing {id:?} should fail gate"
        );
    }

    // 4. Wrong `ReleaseId` on `ct_eq_32` (RP-3 -> RP-4).
    {
        let mut rps = base_rps.clone();
        let rp = rps.iter_mut().find(|r| r.symbol == "ct_eq_32").unwrap();
        rp.spec.id = ReleaseId::Rp4;
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps).is_err());
    }

    // 5. Over-wide `Reg` width (`W8 -> W16` on RP-3 `ct_eq_32`, `W32 -> W64` on RP-7 `compute_syn_cookie`).
    {
        let mut rps = base_rps.clone();
        let rp = rps.iter_mut().find(|r| r.symbol == "ct_eq_32").unwrap();
        rp.spec.what = ReleaseWhat::Reg {
            reg: REG_RAX,
            width: Width::W16,
        };
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps).is_err());

        let mut rps2 = base_rps.clone();
        let rp2 = rps2
            .iter_mut()
            .find(|r| r.symbol == "compute_syn_cookie")
            .unwrap();
        rp2.spec.what = ReleaseWhat::Reg {
            reg: REG_RAX,
            width: Width::W64,
        };
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps2).is_err());

        let mut rps3 = base_rps.clone();
        let rp3 = rps3
            .iter_mut()
            .find(|r| r.symbol == "compute_syn_cookie_v6")
            .unwrap();
        rp3.spec.what = ReleaseWhat::Reg {
            reg: REG_RAX,
            width: Width::W64,
        };
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps3).is_err());
    }

    // 6. Over-wide `FixedSlice` (`Const` len 48 -> 49 on RP-5 `p384_ecdsa_sign_raw`, 70 -> 71 on RP-6).
    {
        let mut rps = base_rps.clone();
        let rp = rps
            .iter_mut()
            .find(|r| r.symbol == "p384_ecdsa_sign_raw")
            .unwrap();
        if let ReleaseWhat::MemSlice { len_src, .. } = &mut rp.spec.what {
            *len_src = ReleaseValSource::Const(49);
        }
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps).is_err());

        let mut rps2 = base_rps.clone();
        let rp2 = rps2
            .iter_mut()
            .find(|r| r.spec.id == ReleaseId::Rp6 && r.max_bytes == 70)
            .unwrap();
        rp2.max_bytes = 71;
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps2).is_err());
    }

    // 7. Dynamic `len_src` replacing `FixedSlice` `Const` on RP-5.
    {
        let mut rps = base_rps.clone();
        let rp = rps
            .iter_mut()
            .find(|r| r.symbol == "p384_ecdsa_sign_raw")
            .unwrap();
        if let ReleaseWhat::MemSlice { len_src, .. } = &mut rp.spec.what {
            *len_src = ReleaseValSource::Reg {
                reg: REG_RAX,
                width: Width::W64,
            };
        }
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps).is_err());
    }

    // 8. Over-wide `DynamicSlice` `max_bytes` (`16_406 -> 16_407` on RP-1, `4_096 -> 4_097` on RP-2 `gcp_boot_sync`).
    {
        let mut rps = base_rps.clone();
        let rp = rps
            .iter_mut()
            .find(|r| r.symbol == "encrypt_tls13_record")
            .unwrap();
        rp.max_bytes += 1;
        let err = enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps).unwrap_err();
        assert!(
            err.contains("exceeds policy ceiling"),
            "unexpected err: {err}"
        );

        let mut rps2 = base_rps.clone();
        let rp2 = rps2
            .iter_mut()
            .find(|r| r.symbol == "p384_ecdsa_sign_raw")
            .unwrap();
        rp2.max_bytes += 1;
        assert!(enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps2).is_err());

        // Over-wide formal `ReleaseWhat::MemSlice::max_len` on RP-2s (`16_384 -> 16_385`)
        // and RP-5 (`48 -> 49`) must fail even when `act.max_bytes` matches policy.
        let mut rps3 = base_rps.clone();
        let rp3 = rps3
            .iter_mut()
            .find(|r| r.symbol == "try_plan_buffered_http" && r.max_bytes == 16_384)
            .unwrap();
        if let ReleaseWhat::MemSlice { max_len, .. } = &mut rp3.spec.what {
            *max_len += 1;
        }
        let err3 = enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps3).unwrap_err();
        assert!(
            err3.contains("MemSlice max_len") && err3.contains("exceeds policy ceiling"),
            "unexpected err: {err3}"
        );

        let mut rps4 = base_rps.clone();
        let rp4 = rps4
            .iter_mut()
            .find(|r| r.symbol == "p384_ecdsa_sign_raw")
            .unwrap();
        if let ReleaseWhat::MemSlice { max_len, .. } = &mut rp4.spec.what {
            *max_len += 1;
        }
        let err4 = enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps4).unwrap_err();
        assert!(
            err4.contains("MemSlice max_len") && err4.contains("fixed len"),
            "unexpected err: {err4}"
        );
    }

    // 9. Synthetic PE `.reloc` entry overlapping `RAW_ORIGIN_VERIFY_TOKEN` (`SecretRo`) must fail.
    {
        let tok_vma = find_origin_verify_token_vma(&pe, &symbols).unwrap();
        let mut bad_pe = pe.clone();
        bad_pe.reloc_ranges.push((tok_vma + 8, 8));
        let err = enforce_secrecy_policy_gate(&bad_pe, &symbols, &layout, &base_rps).unwrap_err();
        assert!(
            err.contains("RAW_ORIGIN_VERIFY_TOKEN"),
            "unexpected err: {err}"
        );
    }
}

#[test]
fn public_only_contracts_exclude_all_secret_regions() {
    use crate::common::load_built_kernel;
    use uws_ct_contracts::boundaries::build_for_kernel_secrecy;
    use uws_ct_contracts::boundaries::registry::KernelContractEnv;
    use uws_ct_explorer::contracts::types::BoundaryModuleId;
    use uws_x86_ct::symbolic::domain::{RegionDefault, RegionKind};

    let (pe, symbols) = load_built_kernel();
    let placement = SteadyStatePlacement::from_kernel_map(&symbols).expect("SteadyStatePlacement");
    let globals = collect_steady_state_globals(&symbols).expect("globals");
    let func_static_refs = std::collections::HashMap::new();
    let table = build_for_kernel_secrecy(
        &pe,
        &symbols,
        &globals,
        &func_static_refs,
        TEST_SENTINEL_RIP,
        placement,
    )
    .expect("build_for_kernel_secrecy must succeed");

    let public_only_ids = [
        BoundaryModuleId::ArchIdleWait,
        BoundaryModuleId::VirtioNetSend,
        BoundaryModuleId::HttpPlainRetxTick,
        BoundaryModuleId::NetWriteArpReply,
    ];
    for id in public_only_ids {
        let Some(c) = table.contracts.iter().find(|m| m.id == id) else {
            continue;
        };
        let mut specs = vec![&c.spec];
        specs.extend(c.alt_specs.iter());
        for spec in specs {
            // Allow `tx` write-only `out_buf` on the `@stack_tx` variant where `tx` is `Secret` on entry.
            let allow_out: Vec<u8> = spec
                .regions
                .iter()
                .enumerate()
                .filter(|(idx, r)| *idx >= 1 && r.default_class == RegionDefault::Secret)
                .map(|(idx, _)| idx as u8)
                .collect();
            KernelContractEnv::assert_public_only_spec(spec, &allow_out)
                .unwrap_or_else(|e| panic!("public_only module `{}` failed check: {e}", spec.name));
        }
    }

    // Negative: tampering a `public_only` spec with `RegionKind::SecretRo` must fail.
    let mut bad_spec = table.contracts[0].spec.clone();
    if bad_spec.regions.len() > 1 {
        bad_spec.regions[1].kind = RegionKind::SecretRo;
        assert!(KernelContractEnv::assert_public_only_spec(&bad_spec, &[]).is_err());
    }
}

#[test]
fn m3_reachability_check_positive_and_negative() {
    use uws_ct_contracts::boundaries::{
        BoundaryModuleId, SecrecyModuleReachability, compute_and_verify_secrecy_reachability,
        load_all_module_ids,
    };
    use uws_ct_contracts::steady_state::compute_transitive_static_refs;

    let (pe, symbols, layout, _) = load_real_m3_fixture();
    let globals = collect_steady_state_globals(&symbols).expect("collect globals");
    let (base_static_refs, _) =
        compute_transitive_static_refs(&pe, &symbols, layout.run_network_rip, &globals)
            .expect("compute_transitive_static_refs");
    let all_ids = load_all_module_ids().expect("load_all_module_ids");

    let reach = compute_and_verify_secrecy_reachability(&symbols, &base_static_refs, &all_ids)
        .expect("real kernel reachability must match declared in_m3");
    assert!(matches!(
        reach.get(&BoundaryModuleId::IsrEoi),
        Some(SecrecyModuleReachability::InM3 { .. })
    ));

    // Negative (a): removing a reachable InM3 function from serve_loop_reachable must fail.
    let in_m3_rip = reach
        .iter()
        .find_map(|(&id, &r)| {
            if id != BoundaryModuleId::IsrEoi
                && let SecrecyModuleReachability::InM3 { rip } = r
            {
                Some(rip)
            } else {
                None
            }
        })
        .expect("at least one non-ISR InM3 module");
    let mut missing_refs = base_static_refs.clone();
    missing_refs.remove(&in_m3_rip);
    assert!(compute_and_verify_secrecy_reachability(&symbols, &missing_refs, &all_ids).is_err());

    // Negative (b): artificially adding a BootOnly function into serve_loop_reachable must fail.
    if let Some(boot_only_rip) = reach.iter().find_map(|(_, &r)| match r {
        SecrecyModuleReachability::BootOnly { rip } => Some(rip),
        _ => None,
    }) {
        let mut extra_refs = base_static_refs;
        extra_refs.insert(boot_only_rip, std::collections::HashSet::new());
        assert!(compute_and_verify_secrecy_reachability(&symbols, &extra_refs, &all_ids).is_err());
    }
}

#[test]
fn m3_boot_to_serve_handoff_positive_and_negative() {
    use uws_ct_contracts::secrecy_policy::{BootGlobalHandoffClass, verify_boot_to_serve_handoff};

    let (pe, symbols, _, _) = load_real_m3_fixture();
    let observed = verify_boot_to_serve_handoff(&pe, &symbols)
        .expect("boot_phase writable globals must all be classified");
    assert!(
        observed
            .iter()
            .any(|h| h.symbol_name.contains("LIVE_TLS_CFG")),
        "expected LIVE_TLS_CFG in boot_phase handoff"
    );
    assert!(
        observed.iter().any(|h| h.symbol_name.contains("LIVE_NET")),
        "expected LIVE_NET in boot_phase handoff"
    );
    let buffers = observed
        .iter()
        .find(|h| h.symbol_name.contains("BUFFERS"))
        .expect("expected BUFFERS in boot_phase handoff");
    assert_eq!(
        buffers.class,
        BootGlobalHandoffClass::DmaRxScrubbedOnPopAndTxSink
    );
    assert!(
        buffers.justification.contains("unconsumed"),
        "BUFFERS justification must note unconsumed late DMA RX packets"
    );

    // Negative 1: renaming a known writable static to an unclassified name must fail closed.
    let mut bad_symbols = symbols.clone();
    let idx = bad_symbols
        .iter()
        .position(|(_, name)| name.ends_with("LIVE_NET"))
        .expect("LIVE_NET symbol");
    bad_symbols[idx].1 = "uws_kernel::UNCLASSIFIED_SECRET_STATIC".to_string();
    let err = verify_boot_to_serve_handoff(&pe, &bad_symbols)
        .expect_err("unclassified writable global must fail handoff gate");
    assert!(
        err.contains("UNCLASSIFIED_SECRET_STATIC"),
        "unexpected error: {err}"
    );

    // Negative 2: mangled Rust v0 length-suffix collision (`17BUFFERS` must NOT match `7BUFFERS`).
    let mut collide_symbols = symbols;
    let b_idx = collide_symbols
        .iter()
        .position(|(_, name)| name.contains("7BUFFERS"))
        .expect("BUFFERS symbol");
    collide_symbols[b_idx].1 = "_RNvNtCsabc_10virtio_net17BUFFERS".to_string();
    let err = verify_boot_to_serve_handoff(&pe, &collide_symbols)
        .expect_err("17BUFFERS must not collide with 7BUFFERS");
    assert!(err.contains("17BUFFERS"), "unexpected error: {err}");

    // Negative 3: synthetic `boot_phase` snippets exercising previously-wildcarded `X86Inst`
    // variants (`Push [rip+disp]`, `Xchg [rip+disp]`, `BitTest [rip+disp]`) and `Hlt` fallthrough.
    let code_base: u64 = 0x1000_0000;
    let rw_base: u64 = 0x2000_0000;
    let syn_symbols = vec![
        (code_base, "boot_phase".to_string()),
        (rw_base, "uws_kernel::UNCLASSIFIED_RW_GLOBAL".to_string()),
    ];
    let mk_pe = |code: Vec<u8>| PeSections {
        image_base: code_base,
        code_base,
        code,
        rdata_base: 0x3000_0000,
        rdata: Vec::new(),
        rw_ranges: vec![(rw_base, 64)],
        reloc_ranges: Vec::new(),
        entry_point: code_base,
        section_rvas: Vec::new(),
    };
    let disp_for =
        |next_rip: u64| -> [u8; 4] { (rw_base.wrapping_sub(next_rip) as i32).to_le_bytes() };

    // (a) `push qword ptr [rip + disp32]; ret`
    let mut c_push = vec![0xff, 0x35];
    c_push.extend_from_slice(&disp_for(code_base + 6));
    c_push.push(0xc3);
    assert!(
        verify_boot_to_serve_handoff(&mk_pe(c_push), &syn_symbols)
            .unwrap_err()
            .contains("UNCLASSIFIED_RW_GLOBAL"),
        "Push [rip+disp] must be audited"
    );

    // (b) `xchg rax, qword ptr [rip + disp32]; ret`
    let mut c_xchg = vec![0x48, 0x87, 0x05];
    c_xchg.extend_from_slice(&disp_for(code_base + 7));
    c_xchg.push(0xc3);
    assert!(
        verify_boot_to_serve_handoff(&mk_pe(c_xchg), &syn_symbols)
            .unwrap_err()
            .contains("UNCLASSIFIED_RW_GLOBAL"),
        "Xchg [rip+disp] must be audited"
    );

    // (c) `bt dword ptr [rip + disp32], 0; ret`
    let mut c_bt = vec![0x0f, 0xba, 0x25];
    c_bt.extend_from_slice(&disp_for(code_base + 8));
    c_bt.push(0x00);
    c_bt.push(0xc3);
    assert!(
        verify_boot_to_serve_handoff(&mk_pe(c_bt), &syn_symbols)
            .unwrap_err()
            .contains("UNCLASSIFIED_RW_GLOBAL"),
        "BitTest [rip+disp] must be audited"
    );

    // (d) `hlt; mov rax, [rip + disp32]; ret`
    let mut c_hlt = vec![0xf4, 0x48, 0x8b, 0x05];
    c_hlt.extend_from_slice(&disp_for(code_base + 8));
    c_hlt.push(0xc3);
    assert!(
        verify_boot_to_serve_handoff(&mk_pe(c_hlt), &syn_symbols)
            .unwrap_err()
            .contains("UNCLASSIFIED_RW_GLOBAL"),
        "instructions after Hlt must be audited"
    );
}

#[test]
fn m3_boot_to_serve_layout_compatibility_positive_and_negative() {
    use uws_ct_contracts::secrecy_policy::verify_boot_to_serve_layout_compat;
    use uws_x86_ct::symbolic::domain::RegionValInvKind;

    let (pe, symbols, base_layout, _) = load_real_m3_fixture();
    let globals = collect_steady_state_globals(&symbols).unwrap();
    let tok_vma = find_origin_verify_token_vma(&pe, &symbols).unwrap();
    let find_g = |name: &str| globals.iter().find(|g| g.name == name).unwrap();

    // Positive: actual M2 (run_network) -> M3 (serve_loop) layouts pass Verus compatibility check.
    verify_boot_to_serve_layout_compat(&pe, &symbols, &base_layout)
        .expect("real M2->M3 layouts must pass check_boot_to_serve_layout_compatibility");

    // 1. Downgrade RAW_ORIGIN_VERIFY_TOKEN from SecretRo -> ImageRdata.
    {
        let mut l = base_layout.clone();
        let idx = find_region_idx(&l, tok_vma, 64);
        l.regions[idx].kind = RegionKind::ImageRdata;
        assert!(verify_boot_to_serve_layout_compat(&pe, &symbols, &l).is_err());
    }

    // 2. Narrow LIVE_TLS_CFG StridedSecretRanges (drops secret bytes).
    {
        let mut l = base_layout.clone();
        let g = find_g("LIVE_TLS_CFG");
        let idx = find_region_idx(&l, g.base, g.len);
        let RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            mut ranges,
        } = l.regions[idx].default_class
        else {
            panic!("expected StridedSecretRanges on LIVE_TLS_CFG");
        };
        ranges.r0.end -= 1;
        l.regions[idx].default_class = RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            ranges,
        };
        assert!(verify_boot_to_serve_layout_compat(&pe, &symbols, &l).is_err());
    }

    // 3. Public entry_override inside LIVE_TLS_CFG secret field.
    {
        let mut l = base_layout.clone();
        let g = find_g("LIVE_TLS_CFG");
        let idx = find_region_idx(&l, g.base, g.len) as u8;
        l.entry_overrides.push(TrackedMemByte {
            region_idx: idx,
            off: 0x2020,
            val: AbsByte::Const(0),
        });
        assert!(verify_boot_to_serve_layout_compat(&pe, &symbols, &l).is_err());
    }

    // 4. Downgrade StackFrame (region 0) to PubUnknown.
    {
        let mut l = base_layout.clone();
        l.regions[0].default_class = RegionDefault::PubUnknown;
        assert!(verify_boot_to_serve_layout_compat(&pe, &symbols, &l).is_err());
    }

    // 5. Mutate a RegionValInv bound in m3 layout so it no longer matches m2.
    {
        let mut l = base_layout.clone();
        match &mut l.region_invs[0].kind {
            RegionValInvKind::WordRange { hi, .. } => *hi += 1,
            RegionValInvKind::PtrInRegion { min_rem_len, .. } => *min_rem_len += 1,
        }
        assert!(verify_boot_to_serve_layout_compat(&pe, &symbols, &l).is_err());
    }

    // 6. Mismatched stack_top or isr_entry_rip.
    {
        let mut l = base_layout.clone();
        l.stack_top += 4096;
        assert!(verify_boot_to_serve_layout_compat(&pe, &symbols, &l).is_err());
        let mut l2 = base_layout.clone();
        l2.isr_entry_rip += 1;
        assert!(verify_boot_to_serve_layout_compat(&pe, &symbols, &l2).is_err());
    }

    // 7. Flip `is_dma` on `BUFFERS.rx`.
    {
        let mut l = base_layout;
        let g = find_g("BUFFERS.rx");
        let idx = find_region_idx(&l, g.base, g.len);
        l.regions[idx].is_dma = false;
        assert!(verify_boot_to_serve_layout_compat(&pe, &symbols, &l).is_err());
    }
}

#[test]
fn m2_and_m3_real_layout_witnesses() {
    use uws_ct_contracts::steady_state::build_steady_state_layout;
    use uws_ct_contracts::witness::{
        build_and_verify_h_boot_1_secrecy_pair_witness, build_and_verify_h_boot_1_witness,
    };

    let (pe, symbols) = load_built_kernel();
    let placement = SteadyStatePlacement::from_kernel_map(&symbols)
        .expect("SteadyStatePlacement::from_kernel_map");
    let globals = collect_steady_state_globals(&symbols).expect("collect_steady_state_globals");
    let (m2_layout, _) =
        build_steady_state_layout(&pe, &symbols, TEST_SENTINEL_RIP, &globals, placement)
            .expect("build_steady_state_layout");

    let m2_report = build_and_verify_h_boot_1_witness(&m2_layout, pe.rdata_base, &pe.rdata)
        .expect("M2 real BOOTX64.EFI layout witness must satisfy spec_h_boot_1");
    assert!(
        m2_report.num_regions >= 12,
        "expected >= 12 regions, got {}",
        m2_report.num_regions
    );
    assert_eq!(m2_report.num_region_invs, 25);
    assert_eq!(m2_report.num_ptr_invs, 4);
    assert_eq!(m2_report.num_word_range_invs, 21);
    assert_eq!(m2_report.overlapping_word_range_pairs, 6);
    assert!(m2_report.isr_gap_bytes >= 128);
    assert!(m2_report.stack_ret_addr_ro_in_rel_rw_in_s);

    let m3_layout = build_secrecy_steady_state_layout(&pe, &symbols, TEST_SENTINEL_RIP, placement)
        .expect("build_secrecy_steady_state_layout");
    let m3_report =
        build_and_verify_h_boot_1_secrecy_pair_witness(&m3_layout, pe.rdata_base, &pe.rdata)
            .expect("M3 real BOOTX64.EFI layout pair witness must satisfy spec_h_boot_1_m3_pair");
    assert!(
        m3_report.num_regions >= 12,
        "expected >= 12 M3 regions, got {}",
        m3_report.num_regions
    );
    assert_eq!(m3_report.num_region_invs, 25);
    assert_eq!(m3_report.num_ptr_invs, 4);
    assert_eq!(m3_report.num_word_range_invs, 21);
    assert_eq!(m3_report.overlapping_word_range_pairs, 6);
    assert!(m3_report.isr_gap_bytes >= 128);
    assert!(m3_report.stack_ret_addr_ro_in_rel_rw_in_s);
    assert_eq!(m3_report.secret_ro_diff_bytes, 64);
    assert!(m3_report.stack_frame_diff_bytes > 0);
    assert!(m3_report.strided_secret_diff_bytes > 0);
    assert!(m3_report.secret_diff_bytes > 64);

    // Negative check: violating the 128 B ISR gap below regions[0] must fail closed.
    let mut bad_gap = m2_layout;
    let stack_lo = bad_gap.stack_top - (512 * 1024);
    let new_base_node = bad_gap.func_nodes.len() as u16;
    bad_gap.func_nodes.push(SymNode::Const(stack_lo + 64));
    bad_gap.regions[0].base_node = new_base_node;
    let err = build_and_verify_h_boot_1_witness(&bad_gap, pe.rdata_base, &pe.rdata)
        .expect_err("64 B ISR gap must fail closed");
    assert!(err.contains("ISR gap"), "unexpected err: {err}");
}

#[test]
fn m1_all_88_entries_non_vacuous_and_reach_sentinel() {
    use uws_ct_contracts::leaf_ct::collect_all_leaf_ct_specs;
    use uws_ct_contracts::witness::verify_leaf_ct_entry_witness_and_exec;

    let (pe, symbols) = load_built_kernel();
    let specs = collect_all_leaf_ct_specs(&pe, &symbols, TEST_SENTINEL_RIP)
        .expect("collect_all_leaf_ct_specs");
    assert_eq!(
        specs.len(),
        90,
        "expected exactly 90 inductive M1 certificates"
    );

    let mut with_secret_inputs = 0usize;
    for (idx, spec) in specs.iter().enumerate() {
        let rep = verify_leaf_ct_entry_witness_and_exec(
            &pe,
            &spec.label,
            spec.entry_rip,
            TEST_SENTINEL_RIP,
            &spec.builder,
            20_000_000,
        )
        .unwrap_or_else(|e| {
            panic!(
                "M1-{:02} `{}` failed anti-vacuity/exec witness: {e}",
                idx + 1,
                spec.label
            )
        });
        assert!(rep.steps_s1 > 0 && rep.steps_s2 > 0);
        if rep.has_secret_inputs {
            with_secret_inputs += 1;
        }
    }
    assert!(
        with_secret_inputs > 0,
        "expected M1 entries with differing secret inputs"
    );
}

#[test]
fn rp2s_x_origin_verify_scrubbing_and_dynamic_slice_caps() {
    use uws_ct_contracts::secrecy_policy::PolicyReleaseShape;
    use uws_x86_ct::isa::decoder::decode_x86_64;
    use uws_x86_ct::isa::model::X86Inst;

    // 1. Concrete scrubbing test: `authenticate_and_redact_origin_verify_ct` scrubs every byte
    //    of `X-Origin-Verify` before `RP-2s` (`ct_release_slice`) exposes the header slice.
    let secret_tok = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let mut wrong_tok = secret_tok;
    wrong_tok[0] ^= 0x01;

    let build_req = |headers: &str| -> (Vec<u8>, [u8; 16384]) {
        let raw = format!("GET / HTTP/1.1\r\nHost: example.com\r\n{headers}\r\n");
        let bytes = raw.into_bytes();
        let mut buf = [0u8; 16384];
        buf[..bytes.len()].copy_from_slice(&bytes);
        (bytes, buf)
    };

    // (a) Valid token: accepted, completely scrubbed to `b'x'` (`0x78`).
    let (raw, mut buf) = build_req(&format!(
        "X-Origin-Verify: {}\r\n",
        core::str::from_utf8(&secret_tok).unwrap()
    ));
    let (release_len, ok) =
        uws_http::authenticate_and_redact_origin_verify_ct(&mut buf, raw.len(), &secret_tok);
    assert!(ok, "matching X-Origin-Verify token must authenticate");
    assert_eq!(release_len, raw.len());
    let released = &buf[..release_len];
    assert!(
        !released.windows(secret_tok.len()).any(|w| w == secret_tok),
        "secret X-Origin-Verify token leaked into RP-2s released slice"
    );
    assert!(
        released.windows(64).any(|w| w.iter().all(|&b| b == 0x78)),
        "expected X-Origin-Verify value to be scrubbed to 0x78 ('x')"
    );

    // (b) Wrong token: rejected, still completely scrubbed before RP-2s release.
    let (raw, mut buf) = build_req(&format!(
        "x-origin-verify: {}\r\n",
        core::str::from_utf8(&wrong_tok).unwrap()
    ));
    let (release_len, ok) =
        uws_http::authenticate_and_redact_origin_verify_ct(&mut buf, raw.len(), &secret_tok);
    assert!(!ok, "mismatched token must fail auth");
    assert_eq!(release_len, raw.len());
    assert!(
        !buf[..release_len]
            .windows(wrong_tok.len())
            .any(|w| w == wrong_tok),
        "wrong X-Origin-Verify token leaked into RP-2s released slice"
    );

    // (c) Duplicate headers: rejected, BOTH header values scrubbed before RP-2s release.
    let (raw, mut buf) = build_req(&format!(
        "X-Origin-Verify: {}\r\nX-Origin-Verify: {}\r\n",
        core::str::from_utf8(&secret_tok).unwrap(),
        core::str::from_utf8(&wrong_tok).unwrap()
    ));
    let (release_len, ok) =
        uws_http::authenticate_and_redact_origin_verify_ct(&mut buf, raw.len(), &secret_tok);
    assert!(!ok, "duplicate X-Origin-Verify headers must fail auth");
    assert_eq!(release_len, raw.len());
    assert!(
        !buf[..release_len]
            .windows(secret_tok.len())
            .any(|w| w == secret_tok)
    );
    assert!(
        !buf[..release_len]
            .windows(wrong_tok.len())
            .any(|w| w == wrong_tok)
    );

    // (d) Incomplete header block (missing `\r\n\r\n`): nothing released at RP-2s.
    let incomplete = format!(
        "GET / HTTP/1.1\r\nX-Origin-Verify: {}\r\n",
        core::str::from_utf8(&secret_tok).unwrap()
    );
    let mut buf = [0u8; 16384];
    buf[..incomplete.len()].copy_from_slice(incomplete.as_bytes());
    let (release_len, ok) =
        uws_http::authenticate_and_redact_origin_verify_ct(&mut buf, incomplete.len(), &secret_tok);
    assert!(!ok);
    assert_eq!(release_len, 0, "incomplete request must release 0 bytes");

    // 2. Verify compiled `try_plan_buffered_http` calls `authenticate_and_redact_origin_verify_ct`
    //    strictly before `ct_release_usize` and `ct_release_slice` (RP-2s).
    let (pe, symbols, layout, base_rps) = load_real_m3_fixture();
    let plan_vma = symbols
        .iter()
        .find(|(_, n)| n.contains("22try_plan_buffered_http"))
        .map(|(v, _)| *v)
        .expect("try_plan_buffered_http symbol");
    let redact_vma = symbols
        .iter()
        .find(|(_, n)| n.contains("authenticate_and_redact_origin_verify_ct"))
        .map(|(v, _)| *v)
        .expect("authenticate_and_redact_origin_verify_ct symbol");
    let rel_usize_vma = symbols
        .iter()
        .find(|(_, n)| n.contains("16ct_release_usize"))
        .map(|(v, _)| *v)
        .expect("ct_release_usize symbol");
    let rel_slice_vma = symbols
        .iter()
        .find(|(_, n)| n.contains("16ct_release_slice"))
        .map(|(v, _)| *v)
        .expect("ct_release_slice symbol");

    let mut cur = plan_vma;
    let end = plan_vma + 0x400;
    let mut first_redact = None;
    let mut first_rel_usize = None;
    let mut first_rel_slice = None;
    while cur < end {
        let off = (cur - pe.code_base) as usize;
        let Some((inst, len)) = decode_x86_64(&pe.code, off, cur) else {
            break;
        };
        if let X86Inst::Call { target } = inst {
            if target == redact_vma && first_redact.is_none() {
                first_redact = Some(cur);
            } else if target == rel_usize_vma && first_rel_usize.is_none() {
                first_rel_usize = Some(cur);
            } else if target == rel_slice_vma && first_rel_slice.is_none() {
                first_rel_slice = Some(cur);
            }
        }
        if matches!(inst, X86Inst::Ret) && first_rel_slice.is_some() {
            break;
        }
        cur += len as u64;
    }
    let r_pos = first_redact.expect("call to authenticate_and_redact_origin_verify_ct");
    let u_pos = first_rel_usize.expect("call to ct_release_usize");
    let s_pos = first_rel_slice.expect("call to ct_release_slice (RP-2s)");
    assert!(
        r_pos < u_pos && u_pos < s_pos,
        "expected redact ({r_pos:#x}) < ct_release_usize ({u_pos:#x}) < ct_release_slice ({s_pos:#x})"
    );

    // 3. Verify `DynamicSlice` max-byte caps on `RP-1`, `RP-2s`, `RP-4`, and `RP-8` in
    //    `M3_RELEASE_POINTS`, and confirm bumping any cap by +1 fails `enforce_secrecy_policy_gate`.
    for (id, name, expected_cap) in [
        (ReleaseId::Rp1, "RP-1", 16_406u64),
        (ReleaseId::Rp2, "RP-2s", 16_384u64),
        (ReleaseId::Rp4, "RP-4", 16_384u64),
        (ReleaseId::Rp8, "RP-8", 32u64),
    ] {
        let matching: Vec<_> = M3_RELEASE_POINTS
            .iter()
            .filter(|p| {
                p.rp_id == id
                    && p.rp_name == name
                    && matches!(p.shape, PolicyReleaseShape::DynamicSlice { .. })
            })
            .collect();
        if matching.is_empty() {
            continue;
        }
        for pol in matching {
            let PolicyReleaseShape::DynamicSlice { max_bytes, .. } = pol.shape else {
                unreachable!();
            };
            assert!(
                max_bytes <= expected_cap,
                "{} `{}` DynamicSlice cap {max_bytes} exceeds expected {expected_cap}",
                pol.rp_name,
                pol.symbol
            );
            let mut rps = base_rps.clone();
            let rp = rps
                .iter_mut()
                .find(|r| r.spec.id == id && r.symbol == pol.symbol && r.max_bytes == max_bytes)
                .expect("resolved RP matching policy row");
            rp.max_bytes += 1;
            let err = enforce_secrecy_policy_gate(&pe, &symbols, &layout, &rps)
                .expect_err("exceeding DynamicSlice max_bytes cap must fail closed");
            assert!(
                err.contains("exceeds policy ceiling"),
                "unexpected err for {} `{}`: {err}",
                pol.rp_name,
                pol.symbol
            );
        }
    }
}
