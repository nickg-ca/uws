//! General precision abstract-interpretation rules (reusable across modes):
//! - Rule B3: byte-aligned immediate shift zero-byte lanes (`step_m3_shift_imm_byte_zero_exec`)
//! - Rule B7b: `TEST`/`AND` with constant zero operand (`step_m3_alu_zero_exec`)
//! - Rule B7a: mixed public-prefix memory load (`step_m3_mixed_pub_prefix_load_exec`)

use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::release::*;
use crate::symbolic::step::*;
use vstd::prelude::*;

verus! {

/// Unpacks bytes of `spec_pack_u64(b0..b7)` via `spec_extract_byte`.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_extract_pack_u64_bytes_b3(
    b0: u8,
    b1: u8,
    b2: u8,
    b3: u8,
    b4: u8,
    b5: u8,
    b6: u8,
    b7: u8,
)
    ensures
        ({
            let v = spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7);
            spec_extract_byte(v, 0) == b0
                && spec_extract_byte(v, 1) == b1
                && spec_extract_byte(v, 2) == b2
                && spec_extract_byte(v, 3) == b3
                && spec_extract_byte(v, 4) == b4
                && spec_extract_byte(v, 5) == b5
                && spec_extract_byte(v, 6) == b6
                && spec_extract_byte(v, 7) == b7
        }),
{
    let x0 = b0 as u64;
    let x1 = b1 as u64;
    let x2 = b2 as u64;
    let x3 = b3 as u64;
    let x4 = b4 as u64;
    let x5 = b5 as u64;
    let x6 = b6 as u64;
    let x7 = b7 as u64;
    assert(
        x0 <= 255u64 && x1 <= 255u64 && x2 <= 255u64 && x3 <= 255u64
            && x4 <= 255u64 && x5 <= 255u64 && x6 <= 255u64 && x7 <= 255u64
        ==> ({
            let p = x0 | (x1 << 8u64) | (x2 << 16u64) | (x3 << 24u64)
                | (x4 << 32u64) | (x5 << 40u64) | (x6 << 48u64) | (x7 << 56u64);
            (p & 0xffu64) == x0
                && ((p >> 8u64) & 0xffu64) == x1
                && ((p >> 16u64) & 0xffu64) == x2
                && ((p >> 24u64) & 0xffu64) == x3
                && ((p >> 32u64) & 0xffu64) == x4
                && ((p >> 40u64) & 0xffu64) == x5
                && ((p >> 48u64) & 0xffu64) == x6
                && ((p >> 56u64) & 0xffu64) == x7
        })
    ) by (bit_vector);
}

/// Proves exact byte-lane semantics of concrete `spec_compute_shift` for byte-aligned
/// immediate `Shl` / `Shr` at `W16` / `W32` / `W64` (`0 < masked < bits`, `masked % 8 == 0`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_shift_imm_byte_extract(
    op: ShiftOp,
    w: Width,
    a: u64,
    raw_count: u8,
    f_in: ArchFlags,
    j: int,
)
    requires
        op == ShiftOp::Shl || op == ShiftOp::Shr,
        w == Width::W16 || w == Width::W32 || w == Width::W64,
        ((raw_count & spec_shift_mask(w)) as int) > 0,
        ((raw_count & spec_shift_mask(w)) as int) % 8 == 0,
        ((raw_count & spec_shift_mask(w)) as int) < w.spec_bytes() * 8,
        0 <= j && j < w.spec_bytes(),
    ensures
        ({
            let (res, f_out) = spec_compute_shift(op, w, a, raw_count, f_in);
            let k = ((raw_count & spec_shift_mask(w)) as int) / 8;
            f_out.df == f_in.df
                && match op {
                    ShiftOp::Shl =>
                        if j < k {
                            spec_extract_byte(res, j) == 0u8
                        } else {
                            spec_extract_byte(res, j) == spec_extract_byte(a, j - k)
                        },
                    ShiftOp::Shr =>
                        if j < w.spec_bytes() - k {
                            spec_extract_byte(res, j) == spec_extract_byte(a, j + k)
                        } else {
                            spec_extract_byte(res, j) == 0u8
                        },
                    _ => true,
                }
        }),
{
    reveal(spec_compute_shift);
    let cnt = (raw_count & spec_shift_mask(w)) as u64;
    match (op, w) {
        (ShiftOp::Shl, Width::W16) => {
            assert(cnt == 8u64);
            let ua = a & 0xffffu64;
            let res = (ua << 8u64) & 0xffffu64;
            assert((res & 0xffu64) == 0u64 && ((res >> 8u64) & 0xffu64) == (a & 0xffu64)) by (bit_vector)
                requires res == ((a & 0xffffu64) << 8u64) & 0xffffu64;
        }
        (ShiftOp::Shr, Width::W16) => {
            assert(cnt == 8u64);
            let res = ((a & 0xffffu64) >> 8u64) & 0xffffu64;
            assert((res & 0xffu64) == ((a >> 8u64) & 0xffu64) && ((res >> 8u64) & 0xffu64) == 0u64) by (bit_vector)
                requires res == ((a & 0xffffu64) >> 8u64) & 0xffffu64;
        }
        (ShiftOp::Shl, Width::W32) => {
            if cnt == 8u64 {
                let res = ((a & 0xffffffffu64) << 8u64) & 0xffffffffu64;
                assert((res & 0xffu64) == 0u64
                    && ((res >> 8u64) & 0xffu64) == (a & 0xffu64)
                    && ((res >> 16u64) & 0xffu64) == ((a >> 8u64) & 0xffu64)
                    && ((res >> 24u64) & 0xffu64) == ((a >> 16u64) & 0xffu64)) by (bit_vector)
                    requires res == ((a & 0xffffffffu64) << 8u64) & 0xffffffffu64;
            } else if cnt == 16u64 {
                let res = ((a & 0xffffffffu64) << 16u64) & 0xffffffffu64;
                assert((res & 0xffu64) == 0u64
                    && ((res >> 8u64) & 0xffu64) == 0u64
                    && ((res >> 16u64) & 0xffu64) == (a & 0xffu64)
                    && ((res >> 24u64) & 0xffu64) == ((a >> 8u64) & 0xffu64)) by (bit_vector)
                    requires res == ((a & 0xffffffffu64) << 16u64) & 0xffffffffu64;
            } else {
                assert(cnt == 24u64);
                let res = ((a & 0xffffffffu64) << 24u64) & 0xffffffffu64;
                assert((res & 0xffu64) == 0u64
                    && ((res >> 8u64) & 0xffu64) == 0u64
                    && ((res >> 16u64) & 0xffu64) == 0u64
                    && ((res >> 24u64) & 0xffu64) == (a & 0xffu64)) by (bit_vector)
                    requires res == ((a & 0xffffffffu64) << 24u64) & 0xffffffffu64;
            }
        }
        (ShiftOp::Shr, Width::W32) => {
            if cnt == 8u64 {
                let res = ((a & 0xffffffffu64) >> 8u64) & 0xffffffffu64;
                assert((res & 0xffu64) == ((a >> 8u64) & 0xffu64)
                    && ((res >> 8u64) & 0xffu64) == ((a >> 16u64) & 0xffu64)
                    && ((res >> 16u64) & 0xffu64) == ((a >> 24u64) & 0xffu64)
                    && ((res >> 24u64) & 0xffu64) == 0u64) by (bit_vector)
                    requires res == ((a & 0xffffffffu64) >> 8u64) & 0xffffffffu64;
            } else if cnt == 16u64 {
                let res = ((a & 0xffffffffu64) >> 16u64) & 0xffffffffu64;
                assert((res & 0xffu64) == ((a >> 16u64) & 0xffu64)
                    && ((res >> 8u64) & 0xffu64) == ((a >> 24u64) & 0xffu64)
                    && ((res >> 16u64) & 0xffu64) == 0u64
                    && ((res >> 24u64) & 0xffu64) == 0u64) by (bit_vector)
                    requires res == ((a & 0xffffffffu64) >> 16u64) & 0xffffffffu64;
            } else {
                assert(cnt == 24u64);
                let res = ((a & 0xffffffffu64) >> 24u64) & 0xffffffffu64;
                assert((res & 0xffu64) == ((a >> 24u64) & 0xffu64)
                    && ((res >> 8u64) & 0xffu64) == 0u64
                    && ((res >> 16u64) & 0xffu64) == 0u64
                    && ((res >> 24u64) & 0xffu64) == 0u64) by (bit_vector)
                    requires res == ((a & 0xffffffffu64) >> 24u64) & 0xffffffffu64;
            }
        }
        (ShiftOp::Shl, Width::W64) => {
            if cnt == 8u64 {
                let res = ((a & 0xffffffff_ffffffffu64) << 8u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == 0u64
                    && ((res >> 8u64) & 0xffu64) == (a & 0xffu64)
                    && ((res >> 16u64) & 0xffu64) == ((a >> 8u64) & 0xffu64)
                    && ((res >> 24u64) & 0xffu64) == ((a >> 16u64) & 0xffu64)
                    && ((res >> 32u64) & 0xffu64) == ((a >> 24u64) & 0xffu64)
                    && ((res >> 40u64) & 0xffu64) == ((a >> 32u64) & 0xffu64)
                    && ((res >> 48u64) & 0xffu64) == ((a >> 40u64) & 0xffu64)
                    && ((res >> 56u64) & 0xffu64) == ((a >> 48u64) & 0xffu64)) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) << 8u64) & 0xffffffff_ffffffffu64;
            } else if cnt == 16u64 {
                let res = ((a & 0xffffffff_ffffffffu64) << 16u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == 0u64
                    && ((res >> 8u64) & 0xffu64) == 0u64
                    && ((res >> 16u64) & 0xffu64) == (a & 0xffu64)
                    && ((res >> 24u64) & 0xffu64) == ((a >> 8u64) & 0xffu64)
                    && ((res >> 32u64) & 0xffu64) == ((a >> 16u64) & 0xffu64)
                    && ((res >> 40u64) & 0xffu64) == ((a >> 24u64) & 0xffu64)
                    && ((res >> 48u64) & 0xffu64) == ((a >> 32u64) & 0xffu64)
                    && ((res >> 56u64) & 0xffu64) == ((a >> 40u64) & 0xffu64)) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) << 16u64) & 0xffffffff_ffffffffu64;
            } else if cnt == 24u64 {
                let res = ((a & 0xffffffff_ffffffffu64) << 24u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == 0u64
                    && ((res >> 8u64) & 0xffu64) == 0u64
                    && ((res >> 16u64) & 0xffu64) == 0u64
                    && ((res >> 24u64) & 0xffu64) == (a & 0xffu64)
                    && ((res >> 32u64) & 0xffu64) == ((a >> 8u64) & 0xffu64)
                    && ((res >> 40u64) & 0xffu64) == ((a >> 16u64) & 0xffu64)
                    && ((res >> 48u64) & 0xffu64) == ((a >> 24u64) & 0xffu64)
                    && ((res >> 56u64) & 0xffu64) == ((a >> 32u64) & 0xffu64)) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) << 24u64) & 0xffffffff_ffffffffu64;
            } else if cnt == 32u64 {
                let res = ((a & 0xffffffff_ffffffffu64) << 32u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == 0u64
                    && ((res >> 8u64) & 0xffu64) == 0u64
                    && ((res >> 16u64) & 0xffu64) == 0u64
                    && ((res >> 24u64) & 0xffu64) == 0u64
                    && ((res >> 32u64) & 0xffu64) == (a & 0xffu64)
                    && ((res >> 40u64) & 0xffu64) == ((a >> 8u64) & 0xffu64)
                    && ((res >> 48u64) & 0xffu64) == ((a >> 16u64) & 0xffu64)
                    && ((res >> 56u64) & 0xffu64) == ((a >> 24u64) & 0xffu64)) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) << 32u64) & 0xffffffff_ffffffffu64;
            } else if cnt == 40u64 {
                let res = ((a & 0xffffffff_ffffffffu64) << 40u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == 0u64
                    && ((res >> 8u64) & 0xffu64) == 0u64
                    && ((res >> 16u64) & 0xffu64) == 0u64
                    && ((res >> 24u64) & 0xffu64) == 0u64
                    && ((res >> 32u64) & 0xffu64) == 0u64
                    && ((res >> 40u64) & 0xffu64) == (a & 0xffu64)
                    && ((res >> 48u64) & 0xffu64) == ((a >> 8u64) & 0xffu64)
                    && ((res >> 56u64) & 0xffu64) == ((a >> 16u64) & 0xffu64)) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) << 40u64) & 0xffffffff_ffffffffu64;
            } else if cnt == 48u64 {
                let res = ((a & 0xffffffff_ffffffffu64) << 48u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == 0u64
                    && ((res >> 8u64) & 0xffu64) == 0u64
                    && ((res >> 16u64) & 0xffu64) == 0u64
                    && ((res >> 24u64) & 0xffu64) == 0u64
                    && ((res >> 32u64) & 0xffu64) == 0u64
                    && ((res >> 40u64) & 0xffu64) == 0u64
                    && ((res >> 48u64) & 0xffu64) == (a & 0xffu64)
                    && ((res >> 56u64) & 0xffu64) == ((a >> 8u64) & 0xffu64)) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) << 48u64) & 0xffffffff_ffffffffu64;
            } else {
                assert(cnt == 56u64);
                let res = ((a & 0xffffffff_ffffffffu64) << 56u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == 0u64
                    && ((res >> 8u64) & 0xffu64) == 0u64
                    && ((res >> 16u64) & 0xffu64) == 0u64
                    && ((res >> 24u64) & 0xffu64) == 0u64
                    && ((res >> 32u64) & 0xffu64) == 0u64
                    && ((res >> 40u64) & 0xffu64) == 0u64
                    && ((res >> 48u64) & 0xffu64) == 0u64
                    && ((res >> 56u64) & 0xffu64) == (a & 0xffu64)) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) << 56u64) & 0xffffffff_ffffffffu64;
            }
        }
        (ShiftOp::Shr, Width::W64) => {
            if cnt == 8u64 {
                let res = ((a & 0xffffffff_ffffffffu64) >> 8u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == ((a >> 8u64) & 0xffu64)
                    && ((res >> 8u64) & 0xffu64) == ((a >> 16u64) & 0xffu64)
                    && ((res >> 16u64) & 0xffu64) == ((a >> 24u64) & 0xffu64)
                    && ((res >> 24u64) & 0xffu64) == ((a >> 32u64) & 0xffu64)
                    && ((res >> 32u64) & 0xffu64) == ((a >> 40u64) & 0xffu64)
                    && ((res >> 40u64) & 0xffu64) == ((a >> 48u64) & 0xffu64)
                    && ((res >> 48u64) & 0xffu64) == ((a >> 56u64) & 0xffu64)
                    && ((res >> 56u64) & 0xffu64) == 0u64) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) >> 8u64) & 0xffffffff_ffffffffu64;
            } else if cnt == 16u64 {
                let res = ((a & 0xffffffff_ffffffffu64) >> 16u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == ((a >> 16u64) & 0xffu64)
                    && ((res >> 8u64) & 0xffu64) == ((a >> 24u64) & 0xffu64)
                    && ((res >> 16u64) & 0xffu64) == ((a >> 32u64) & 0xffu64)
                    && ((res >> 24u64) & 0xffu64) == ((a >> 40u64) & 0xffu64)
                    && ((res >> 32u64) & 0xffu64) == ((a >> 48u64) & 0xffu64)
                    && ((res >> 40u64) & 0xffu64) == ((a >> 56u64) & 0xffu64)
                    && ((res >> 48u64) & 0xffu64) == 0u64
                    && ((res >> 56u64) & 0xffu64) == 0u64) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) >> 16u64) & 0xffffffff_ffffffffu64;
            } else if cnt == 24u64 {
                let res = ((a & 0xffffffff_ffffffffu64) >> 24u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == ((a >> 24u64) & 0xffu64)
                    && ((res >> 8u64) & 0xffu64) == ((a >> 32u64) & 0xffu64)
                    && ((res >> 16u64) & 0xffu64) == ((a >> 40u64) & 0xffu64)
                    && ((res >> 24u64) & 0xffu64) == ((a >> 48u64) & 0xffu64)
                    && ((res >> 32u64) & 0xffu64) == ((a >> 56u64) & 0xffu64)
                    && ((res >> 40u64) & 0xffu64) == 0u64
                    && ((res >> 48u64) & 0xffu64) == 0u64
                    && ((res >> 56u64) & 0xffu64) == 0u64) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) >> 24u64) & 0xffffffff_ffffffffu64;
            } else if cnt == 32u64 {
                let res = ((a & 0xffffffff_ffffffffu64) >> 32u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == ((a >> 32u64) & 0xffu64)
                    && ((res >> 8u64) & 0xffu64) == ((a >> 40u64) & 0xffu64)
                    && ((res >> 16u64) & 0xffu64) == ((a >> 48u64) & 0xffu64)
                    && ((res >> 24u64) & 0xffu64) == ((a >> 56u64) & 0xffu64)
                    && ((res >> 32u64) & 0xffu64) == 0u64
                    && ((res >> 40u64) & 0xffu64) == 0u64
                    && ((res >> 48u64) & 0xffu64) == 0u64
                    && ((res >> 56u64) & 0xffu64) == 0u64) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) >> 32u64) & 0xffffffff_ffffffffu64;
            } else if cnt == 40u64 {
                let res = ((a & 0xffffffff_ffffffffu64) >> 40u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == ((a >> 40u64) & 0xffu64)
                    && ((res >> 8u64) & 0xffu64) == ((a >> 48u64) & 0xffu64)
                    && ((res >> 16u64) & 0xffu64) == ((a >> 56u64) & 0xffu64)
                    && ((res >> 24u64) & 0xffu64) == 0u64
                    && ((res >> 32u64) & 0xffu64) == 0u64
                    && ((res >> 40u64) & 0xffu64) == 0u64
                    && ((res >> 48u64) & 0xffu64) == 0u64
                    && ((res >> 56u64) & 0xffu64) == 0u64) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) >> 40u64) & 0xffffffff_ffffffffu64;
            } else if cnt == 48u64 {
                let res = ((a & 0xffffffff_ffffffffu64) >> 48u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == ((a >> 48u64) & 0xffu64)
                    && ((res >> 8u64) & 0xffu64) == ((a >> 56u64) & 0xffu64)
                    && ((res >> 16u64) & 0xffu64) == 0u64
                    && ((res >> 24u64) & 0xffu64) == 0u64
                    && ((res >> 32u64) & 0xffu64) == 0u64
                    && ((res >> 40u64) & 0xffu64) == 0u64
                    && ((res >> 48u64) & 0xffu64) == 0u64
                    && ((res >> 56u64) & 0xffu64) == 0u64) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) >> 48u64) & 0xffffffff_ffffffffu64;
            } else {
                assert(cnt == 56u64);
                let res = ((a & 0xffffffff_ffffffffu64) >> 56u64) & 0xffffffff_ffffffffu64;
                assert((res & 0xffu64) == ((a >> 56u64) & 0xffu64)
                    && ((res >> 8u64) & 0xffu64) == 0u64
                    && ((res >> 16u64) & 0xffu64) == 0u64
                    && ((res >> 24u64) & 0xffu64) == 0u64
                    && ((res >> 32u64) & 0xffu64) == 0u64
                    && ((res >> 40u64) & 0xffu64) == 0u64
                    && ((res >> 48u64) & 0xffu64) == 0u64
                    && ((res >> 56u64) & 0xffu64) == 0u64) by (bit_vector)
                    requires res == ((a & 0xffffffff_ffffffffu64) >> 56u64) & 0xffffffff_ffffffffu64;
            }
        }
        _ => {}
    }
}

pub(crate) proof fn lemma_scan_skip_b3(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    a: u64,
    start: nat,
    target: nat,
)
    requires
        start <= target,
        target <= regions.len(),
        forall|r: int| (start as int) <= r < (target as int) ==> !spec_region_contains(
            spec_region_base(nodes, #[trigger] regions[r], env),
            spec_region_len(nodes, regions[r], env),
            a,
        ),
    ensures
        spec_scan_region_byte(nodes, regions, overrides, env, a, start)
            == spec_scan_region_byte(nodes, regions, overrides, env, a, target),
    decreases target - start,
{
    if start < target {
        lemma_scan_skip_b3(nodes, regions, overrides, env, a, start + 1, target);
    }
}

/// Helper showing `spec_scan_region_byte(..., env_ext, a, idx)` agrees with `env` whenever
/// `env_ext = spec_sync_rw_pub_mem(env, rel_pre_mem)` and `rel_pre_mem[a] == spec_scan_region_byte(..., env, a, 0)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_scan_region_byte_sync_noop(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    rel_pre_mem: Map<u64, SecByte>,
    a: u64,
    idx: nat,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        idx <= regions.len(),
        rel_pre_mem == Map::new(
            spec_all_u64_set(),
            |x: u64| spec_scan_region_byte(nodes, regions, overrides, env, x, 0),
        ),
        forall|r: int| 0 <= r < (idx as int) ==> !spec_region_contains(
            spec_region_base(nodes, #[trigger] regions[r], env),
            spec_region_len(nodes, regions[r], env),
            a,
        ),
    ensures
        spec_scan_region_byte(
            nodes,
            regions,
            overrides,
            spec_sync_rw_pub_mem(env, rel_pre_mem),
            a,
            idx,
        ) == spec_scan_region_byte(nodes, regions, overrides, env, a, idx),
    decreases regions.len() - idx,
{
    let env_ext = spec_sync_rw_pub_mem(env, rel_pre_mem);
    if idx < regions.len() {
        let reg = regions[idx as int];
        lemma_eval_node_same_sym(nodes, reg.base_node as nat, env_ext, env);
        lemma_eval_node_same_sym(nodes, reg.len_node as nat, env_ext, env);
        let base = spec_region_base(nodes, reg, env);
        let len = spec_region_len(nodes, reg, env);
        if spec_region_contains(base, len, a) {
            lemma_all_u64_contains(a);
            match reg.kind {
                RegionKind::ImageRdata | RegionKind::PublicRo | RegionKind::SecretRo => {}
                RegionKind::StackRetAddr { ret_node } => {
                    lemma_eval_node_same_sym(nodes, ret_node as nat, env_ext, env);
                }
                RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
                    let off = (a as int) - (base as int);
                    match spec_lookup_override_opt(overrides, idx as u8, off) {
                        Some(ab) => {
                            match ab {
                                AbsByte::PubExpr { node, .. } => {
                                    lemma_eval_node_same_sym(nodes, node as nat, env_ext, env);
                                }
                                _ => {}
                            }
                        }
                        None => {
                            if spec_region_default_is_pub(reg.default_class, off) {
                                assert(spec_scan_region_byte(nodes, regions, overrides, env, a, 0)
                                    == spec_scan_region_byte(nodes, regions, overrides, env, a, idx)) by {
                                    lemma_scan_skip_b3(nodes, regions, overrides, env, a, 0, idx);
                                };
                                assert(rel_pre_mem[a] == SecByte::Public(env.rw_pub_mem[a]));
                                assert(env_ext.rw_pub_mem[a] == env.rw_pub_mem[a]);
                            }
                        }
                    }
                }
            }
        } else {
            lemma_scan_region_byte_sync_noop(nodes, regions, overrides, env, rel_pre_mem, a, idx + 1);
        }
    }
}

/// Shows that when a register-only instruction leaves `rel.mem` unchanged,
/// `spec_sync_rw_pub_mem(env, rel_pre.mem)` preserves instantiated memory and `spec_with_pub_ranges`.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_sync_rw_pub_mem_noop_on_pre(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    old_regs: Seq<AbsByte>,
    old_flags: SymFlags,
    old_rip: u64,
    new_regs: Seq<AbsByte>,
    new_flags: SymFlags,
    new_rip: u64,
    inst: X86Inst,
    inst_len: u64,
    env: PubEnv,
) -> (env_ext: PubEnv)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_pub_ranges_wf(prs, regions, nodes.len() as int),
        match inst {
            X86Inst::Shift { dst: RegOrMem::Reg(r), count: ShiftCount::Imm(_), .. } => r < 16u8,
            _ => false,
        },
    ensures
        ({
            let rel_pre = spec_instantiate_rel(nodes, regions, old_regs, old_flags, old_rip, overrides, env);
            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre);
            let env_computed = match rel_step {
                Some(rs) => spec_sync_rw_pub_mem(env, rs.mem),
                None => env,
            };
            let rel_post = spec_instantiate_rel(nodes, regions, new_regs, new_flags, new_rip, overrides, env_ext);
            let rel_w_pre = spec_with_pub_ranges(nodes, regions, prs, env, rel_pre);
            let rel_w_post = spec_with_pub_ranges(nodes, regions, prs, env_ext, rel_post);
            env_ext == env_computed
                && env_ext.vars == env.vars
                && env_ext.pub_mem == env.pub_mem
                && rel_w_post.mem_readable == rel_w_pre.mem_readable
                && rel_w_post.mem_writable == rel_w_pre.mem_writable
                && rel_w_post.mem_sink == rel_w_pre.mem_sink
                && rel_w_post.mem_dma == rel_w_pre.mem_dma
                && rel_w_post.mem == rel_w_pre.mem
                && (forall|r: int| 0 <= r < regions.len() ==> (
                    spec_region_base(nodes, #[trigger] regions[r], env) == spec_region_base(nodes, regions[r], env_ext)
                    && spec_region_len(nodes, regions[r], env) == spec_region_len(nodes, regions[r], env_ext)
                ))
        }),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_shift_ct);
    reveal(spec_write_loc_ct);
    reveal(spec_with_pub_ranges);
    let rel_pre = spec_instantiate_rel(nodes, regions, old_regs, old_flags, old_rip, overrides, env);
    let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
    assert(rel_step.mem == rel_pre.mem);
    let env_ext = spec_sync_rw_pub_mem(env, rel_step.mem);
    let rel_post = spec_instantiate_rel(nodes, regions, new_regs, new_flags, new_rip, overrides, env_ext);
    let rel_w_pre = spec_with_pub_ranges(nodes, regions, prs, env, rel_pre);
    let rel_w_post = spec_with_pub_ranges(nodes, regions, prs, env_ext, rel_post);

    assert forall|r: int| 0 <= r < regions.len() implies
        spec_region_base(nodes, #[trigger] regions[r], env_ext) == spec_region_base(nodes, regions[r], env)
            && spec_region_len(nodes, regions[r], env_ext) == spec_region_len(nodes, regions[r], env)
    by {
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_ext, env);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_ext, env);
    };
    assert forall|a: u64| rel_post.mem[a] == rel_pre.mem[a] by {
        lemma_all_u64_contains(a);
        lemma_scan_region_byte_sync_noop(nodes, regions, overrides, env, rel_pre.mem, a, 0);
    };
    assert(rel_post.mem =~= rel_pre.mem);
    assert forall|a: u64| spec_addr_in_pub_ranges(nodes, regions, prs, env_ext, a)
        == spec_addr_in_pub_ranges(nodes, regions, prs, env, a) by {
        reveal(spec_addr_in_pub_ranges);
        assert forall|j: int| 0 <= j < prs.len() implies
            spec_addr_in_pub_range(nodes, regions, #[trigger] prs[j], env_ext, a)
                == spec_addr_in_pub_range(nodes, regions, prs[j], env, a)
        by {
            let _pr = prs[j];
            lemma_eval_node_same_sym(nodes, _pr.off_node as nat, env_ext, env);
            lemma_eval_node_same_sym(nodes, _pr.len_node as nat, env_ext, env);
            let reg = regions[_pr.region_idx as int];
            lemma_eval_node_same_sym(nodes, reg.base_node as nat, env_ext, env);
            lemma_eval_node_same_sym(nodes, reg.len_node as nat, env_ext, env);
        };
    };
    assert forall|a: u64|
        rel_w_post.mem[a] == rel_w_pre.mem[a]
            && rel_w_post.mem_readable[a] == rel_w_pre.mem_readable[a]
            && rel_w_post.mem_writable[a] == rel_w_pre.mem_writable[a]
            && rel_w_post.mem_sink[a] == rel_w_pre.mem_sink[a]
            && rel_w_post.mem_dma[a] == rel_w_pre.mem_dma[a]
    by {
        lemma_all_u64_contains(a);
    };
    assert(rel_w_post.mem =~= rel_w_pre.mem);
    assert(rel_w_post.mem_readable =~= rel_w_pre.mem_readable);
    assert(rel_w_post.mem_writable =~= rel_w_pre.mem_writable);
    assert(rel_w_post.mem_sink =~= rel_w_pre.mem_sink);
    assert(rel_w_post.mem_dma =~= rel_w_pre.mem_dma);
    env_ext
}

fn shift_byte_lane_b3(
    sh_op: ShiftOp,
    wb: usize,
    k: usize,
    j: usize,
    old_w: AbsWord,
    Ghost(num_nodes): Ghost<int>,
) -> (b: AbsByte)
    requires
        0 < k && k < wb && wb <= 8,
        j < 8,
        sh_op == ShiftOp::Shl || sh_op == ShiftOp::Shr,
        spec_abs_word_wf(old_w, num_nodes),
    ensures
        spec_abs_byte_wf(b, num_nodes),
        (j as int) >= (wb as int) ==> b == AbsByte::Const(0u8),
        (j as int) < (wb as int) ==> match sh_op {
            ShiftOp::Shl =>
                if (j as int) < (k as int) {
                    b == AbsByte::Const(0u8)
                } else {
                    b == old_w.bytes[(j as int) - (k as int)]
                },
            ShiftOp::Shr =>
                if (j as int) < (wb as int) - (k as int) {
                    b == old_w.bytes[(j as int) + (k as int)]
                } else {
                    b == AbsByte::Const(0u8)
                },
            _ => true,
        },
{
    if j >= wb {
        AbsByte::Const(0u8)
    } else {
        match sh_op {
            ShiftOp::Shl => {
                if j >= k {
                    let b = old_w.bytes[j - k];
                    proof { assert(spec_abs_byte_wf(old_w.bytes[(j - k) as int], num_nodes)); }
                    b
                } else {
                    AbsByte::Const(0u8)
                }
            }
            ShiftOp::Shr => {
                if j < wb - k {
                    let b = old_w.bytes[j + k];
                    proof { assert(spec_abs_byte_wf(old_w.bytes[(j + k) as int], num_nodes)); }
                    b
                } else {
                    AbsByte::Const(0u8)
                }
            }
            _ => AbsByte::Const(0u8),
        }
    }
}

/// B3: Byte-aligned immediate logical shifts (`shl`/`shr` by a non-zero multiple of 8 < width_bits)
/// on a tainted register zero the shifted-in byte lanes to `AbsByte::Const(0u8)` while preserving
/// taint on shifted source lanes and tainting arithmetic flags (`df` and `if_flag` preserved).
#[verifier::spinoff_prover]
#[verifier::rlimit(70)]
pub(crate) fn step_m3_shift_imm_byte_zero_exec(
    nodes: &[SymNode],
    regions: &[MemRegionSpec],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: u16,
    bound_load: &mut Option<FreshLoadBind>,
    used_pub_r_idx: &mut Option<u8>,
    inst: X86Inst,
    inst_len: u64,
    m3_inst: &M3InstCert<'_>,
) -> (ok: bool)
    requires
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        *old(bound_load) == None,
        m3_inst.pub_range_load.is_none(),
        m3_inst.pub_range_write.is_none(),
        match inst {
            X86Inst::Shift {
                sh_op,
                width,
                has_rex: _,
                dst: RegOrMem::Reg(r),
                count: ShiftCount::Imm(raw_c),
            } => (sh_op == ShiftOp::Shl || sh_op == ShiftOp::Shr)
                && (width == Width::W16 || width == Width::W32 || width == Width::W64)
                && r < 16u8
                && ((raw_c & spec_shift_mask(width)) as int) > 0
                && ((raw_c & spec_shift_mask(width)) as int) % 8 == 0
                && ((raw_c & spec_shift_mask(width)) as int) < width.spec_bytes() * 8,
            _ => false,
        },
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(ov_len) == *old(ov_len)
            && *final(pr_len) == *old(pr_len)
            && final(overrides)@.subrange(0, *final(ov_len) as int) == old(overrides)@.subrange(0, *old(ov_len) as int)
            && final(pub_ranges)@.subrange(0, *final(pr_len) as int) == old(pub_ranges)@.subrange(0, *old(pr_len) as int)
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && *final(bound_load) == None
            && *final(used_pub_r_idx) == None
            && (forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    eval_inst_ext_spec(inst, inst_len, ext, s1),
                    eval_inst_ext_spec(inst, inst_len, ext, s2),
                    spec_m3_post_env(
                        nodes@, regions@, *old(core),
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        cur_var, cur_var, *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env1,
                        s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env2,
                        s2,
                    )
                ]
                ({
                    let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let old_prs = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
                    let post_prs = final(pub_ranges)@.subrange(0, *final(pr_len) as int);
                    let env_ext = spec_m3_post_env(
                        nodes@, regions@, *old(core), old_ovs,
                        cur_var, cur_var, *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    );
                    (rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env1,
                            s1,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env2,
                            s2,
                        )
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2))
                    ==> ({
                        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                        let post_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, post_ovs, env_ext,
                        );
                        let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
                        opt1.is_some()
                            && opt2.is_some()
                            && opt1.unwrap().1 == opt2.unwrap().1
                            && opt1.unwrap().0.rip == final(core).rip
                            && opt2.unwrap().0.rip == final(core).rip
                            && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                            && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                            && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt1.unwrap().0)
                            && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt2.unwrap().0)
                            && opt1.unwrap().0.mem == s1.mem
                            && opt2.unwrap().0.mem == s2.mem
                    })
                }))
        ),
{
    let ghost orig_core = *core;
    let X86Inst::Shift { sh_op, width, has_rex, dst: RegOrMem::Reg(r), count: ShiftCount::Imm(raw_c) } = inst else {
        return false;
    };
    let masked = raw_c & shift_mask(width);
    let k: usize = (masked / 8) as usize;
    let wb: usize = width.byte_len();
    let old_w = read_reg_abs_exec(&core.regs, r, width, has_rex, Ghost(nodes@.len() as int));
    let bytes: [AbsByte; 8] = [
        shift_byte_lane_b3(sh_op, wb, k, 0, old_w, Ghost(nodes@.len() as int)),
        shift_byte_lane_b3(sh_op, wb, k, 1, old_w, Ghost(nodes@.len() as int)),
        shift_byte_lane_b3(sh_op, wb, k, 2, old_w, Ghost(nodes@.len() as int)),
        shift_byte_lane_b3(sh_op, wb, k, 3, old_w, Ghost(nodes@.len() as int)),
        shift_byte_lane_b3(sh_op, wb, k, 4, old_w, Ghost(nodes@.len() as int)),
        shift_byte_lane_b3(sh_op, wb, k, 5, old_w, Ghost(nodes@.len() as int)),
        shift_byte_lane_b3(sh_op, wb, k, 6, old_w, Ghost(nodes@.len() as int)),
        shift_byte_lane_b3(sh_op, wb, k, 7, old_w, Ghost(nodes@.len() as int)),
    ];
    let new_w = AbsWord { bytes };
    write_reg_abs_exec(&mut core.regs, r, width, has_rex, new_w, Ghost(nodes@.len() as int));
    core.flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    core.rip = core.rip.wrapping_add(inst_len);
    *bound_load = None;
    *used_pub_r_idx = None;
    proof {
        let old_ovs = overrides@.subrange(0, *ov_len as int);
        let old_prs = pub_ranges@.subrange(0, *pr_len as int);
        assert forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            #![trigger
                eval_inst_ext_spec(inst, inst_len, ext, s1),
                eval_inst_ext_spec(inst, inst_len, ext, s2),
                spec_m3_post_env(
                    nodes@, regions@, orig_core, old_ovs, cur_var, cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
                    ),
                    param_env1, s1,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
                    ),
                    param_env2, s2,
                )
            ]
            ({
                let rel_w_pre = spec_with_pub_ranges(
                    nodes@, regions@, old_prs, env,
                    spec_instantiate_rel(nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
                );
                rel_matches(rel_w_pre, param_env1, s1)
                    && rel_matches(rel_w_pre, param_env2, s2)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2)
            })
            implies ({
                let env_ext = spec_m3_post_env(
                    nodes@, regions@, orig_core, old_ovs, cur_var, cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                );
                let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                let rel_post = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, old_ovs, env_ext);
                let rel_w_post = spec_with_pub_ranges(nodes@, regions@, old_prs, env_ext, rel_post);
                opt1.is_some()
                    && opt2.is_some()
                    && opt1.unwrap().1 == opt2.unwrap().1
                    && opt1.unwrap().0.rip == core.rip
                    && opt2.unwrap().0.rip == core.rip
                    && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                    && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt1.unwrap().0)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt2.unwrap().0)
                    && opt1.unwrap().0.mem == s1.mem
                    && opt2.unwrap().0.mem == s2.mem
            })
        by {
            reveal(eval_inst_ext_spec);
            reveal(eval_inst_raw_spec);
            reveal(eval_shift_spec);
            reveal(spec_write_loc_concrete);
            reveal(spec_read_reg_concrete);
            reveal(spec_write_reg_concrete);
            reveal(spec_read_reg_rel);
            reveal(spec_write_reg_rel);
            reveal(spec_with_pub_ranges);
            assert(s1.regs.len() == 128 && s2.regs.len() == 128);
            let rel_pre = spec_instantiate_rel(nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env);
            let env_ext = lemma_sync_rw_pub_mem_noop_on_pre(
                nodes@, regions@, old_ovs, old_prs,
                orig_core.regs@, orig_core.flags, orig_core.rip,
                core.regs@, core.flags, core.rip,
                inst, inst_len, env,
            );
            let rel_post = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, old_ovs, env_ext);
            let rel_w_pre = spec_with_pub_ranges(nodes@, regions@, old_prs, env, rel_pre);
            let rel_w_post = spec_with_pub_ranges(nodes@, regions@, old_prs, env_ext, rel_post);
            lemma_region_invs_hold_region_eq(nodes@, regions@, bctx.region_invs@, env, env_ext, s1);
            lemma_region_invs_hold_region_eq(nodes@, regions@, bctx.region_invs@, env, env_ext, s2);
            let base = (r as int) * 8;
            let sw_new = spec_instantiate_word(nodes@, new_w, env_ext);
            assert forall|i: int| 0 <= i < 128 implies
                #[trigger] spec_instantiate_regs(nodes@, orig_core.regs@, env_ext)[i] == rel_pre.regs[i]
            by {
                match orig_core.regs@[i] {
                    AbsByte::PubExpr { node, .. } => {
                        lemma_eval_node_same_sym(nodes@, node as nat, env_ext, env);
                    }
                    _ => {}
                }
            };
            assert(spec_instantiate_regs(nodes@, orig_core.regs@, env_ext) =~= rel_pre.regs);
            assert(rel_post.regs == spec_write_reg_rel(rel_pre.regs, r, width, has_rex, sw_new));
            assert(eval_inst_ext_spec(inst, inst_len, ext, s1).is_some());
            assert(eval_inst_ext_spec(inst, inst_len, ext, s2).is_some());
            let s1_post = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
            let s2_post = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
            assert(s1_post.regs.len() == 128 && s2_post.regs.len() == 128 && rel_post.regs.len() == 128);
            let va1 = spec_read_reg_concrete(s1.regs, r, width, has_rex);
            let va2 = spec_read_reg_concrete(s2.regs, r, width, has_rex);
            lemma_extract_pack_u64_bytes_b3(
                s1.regs[spec_reg_byte_index(r, width, has_rex, 0)],
                if wb >= 2 { s1.regs[base + 1] } else { 0u8 },
                if wb >= 4 { s1.regs[base + 2] } else { 0u8 },
                if wb >= 4 { s1.regs[base + 3] } else { 0u8 },
                if wb >= 8 { s1.regs[base + 4] } else { 0u8 },
                if wb >= 8 { s1.regs[base + 5] } else { 0u8 },
                if wb >= 8 { s1.regs[base + 6] } else { 0u8 },
                if wb >= 8 { s1.regs[base + 7] } else { 0u8 },
            );
            lemma_extract_pack_u64_bytes_b3(
                s2.regs[spec_reg_byte_index(r, width, has_rex, 0)],
                if wb >= 2 { s2.regs[base + 1] } else { 0u8 },
                if wb >= 4 { s2.regs[base + 2] } else { 0u8 },
                if wb >= 4 { s2.regs[base + 3] } else { 0u8 },
                if wb >= 8 { s2.regs[base + 4] } else { 0u8 },
                if wb >= 8 { s2.regs[base + 5] } else { 0u8 },
                if wb >= 8 { s2.regs[base + 6] } else { 0u8 },
                if wb >= 8 { s2.regs[base + 7] } else { 0u8 },
            );
            let (res1, f_out1) = spec_compute_shift(sh_op, width, va1, raw_c, s1.flags);
            let (res2, f_out2) = spec_compute_shift(sh_op, width, va2, raw_c, s2.flags);
            assert forall|jj: int| 0 <= jj < (wb as int) implies (
                sec_byte_matches(#[trigger] rel_post.regs[base + jj], param_env1, s1_post.regs[base + jj])
                && sec_byte_matches(rel_post.regs[base + jj], param_env2, s2_post.regs[base + jj])
            ) by {
                lemma_shift_imm_byte_extract(sh_op, width, va1, raw_c, s1.flags, jj);
                lemma_shift_imm_byte_extract(sh_op, width, va2, raw_c, s2.flags, jj);
                match bytes[jj] {
                    AbsByte::PubExpr { node, .. } => {
                        lemma_eval_node_same_sym(nodes@, node as nat, env_ext, env);
                    }
                    _ => {}
                }
                assert(spec_instantiate_byte(nodes@, bytes[jj], env_ext) == spec_instantiate_byte(nodes@, bytes[jj], env));
                if (match sh_op { ShiftOp::Shl => jj < (k as int), _ => jj >= (wb as int) - (k as int) }) {
                    assert(bytes[jj] == AbsByte::Const(0u8));
                } else {
                    let src_idx = if sh_op == ShiftOp::Shl { jj - (k as int) } else { jj + (k as int) };
                    assert(bytes[jj] == old_w.bytes[src_idx]);
                    assert(old_w.bytes[src_idx] == orig_core.regs@[base + src_idx]);
                    assert(rel_pre.regs[base + src_idx] == spec_instantiate_byte(nodes@, orig_core.regs@[base + src_idx], env));
                    assert(sec_byte_matches(rel_pre.regs[base + src_idx], param_env1, s1.regs[base + src_idx]));
                    assert(sec_byte_matches(rel_pre.regs[base + src_idx], param_env2, s2.regs[base + src_idx]));
                }
            };
            assert forall|i: int| 0 <= i < 128 implies (
                sec_byte_matches(#[trigger] rel_post.regs[i], param_env1, s1_post.regs[i])
                && sec_byte_matches(rel_post.regs[i], param_env2, s2_post.regs[i])
            ) by {
                if base <= i && i < base + (wb as int) {
                    let jj = i - base;
                    assert(i == base + jj);
                } else if width == Width::W32 && base + 4 <= i && i < base + 8 {
                    assert(rel_post.regs[i] == SecByte::Public(0u8));
                    assert(s1_post.regs[i] == 0u8);
                    assert(s2_post.regs[i] == 0u8);
                } else {
                    assert(rel_post.regs[i] == rel_pre.regs[i]);
                    assert(s1_post.regs[i] == s1.regs[i]);
                    assert(s2_post.regs[i] == s2.regs[i]);
                }
            };
            lemma_shift_imm_byte_extract(sh_op, width, va1, raw_c, s1.flags, 0);
            lemma_shift_imm_byte_extract(sh_op, width, va2, raw_c, s2.flags, 0);
            if let AbsFlag::Sym(n) = orig_core.flags.df {
                lemma_eval_node_same_sym(nodes@, n as nat, env_ext, env);
            }
            if let AbsFlag::Sym(n) = orig_core.flags.if_flag {
                lemma_eval_node_same_sym(nodes@, n as nat, env_ext, env);
            }
            assert(rel_post.flags.df == rel_pre.flags.df);
            assert(rel_post.if_flag == rel_pre.if_flag);
            assert(flags_match(rel_post.flags, s1_post.flags));
            assert(flags_match(rel_post.flags, s2_post.flags));
            assert(sec_bit_matches(rel_post.if_flag, s1_post.if_flag));
            assert(sec_bit_matches(rel_post.if_flag, s2_post.if_flag));
            assert(s1_post.rip == core.rip && s2_post.rip == core.rip && rel_post.rip == core.rip);
            assert(eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().1
                == eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().1);
            assert(s1_post.mem == s1.mem && s2_post.mem == s2.mem);
            assert(s1_post.mem_readable == s1.mem_readable && s2_post.mem_readable == s2.mem_readable);
            assert(s1_post.mem_writable == s1.mem_writable && s2_post.mem_writable == s2.mem_writable);
            assert(s1_post.mem_sink == s1.mem_sink && s2_post.mem_sink == s2.mem_sink);
            assert(s1_post.mem_dma == s1.mem_dma && s2_post.mem_dma == s2.mem_dma);
            assert(s1_post.irq_handler_rip == s1.irq_handler_rip && s2_post.irq_handler_rip == s2.irq_handler_rip);
            assert(rel_w_post.regs == rel_post.regs) by { reveal(spec_with_pub_ranges); };
            assert(rel_w_post.flags == rel_post.flags);
            assert(rel_w_post.if_flag == rel_post.if_flag);
            assert(rel_w_post.rip == rel_post.rip);
            assert(rel_w_post.irq_handler_rip == rel_w_pre.irq_handler_rip);
            assert(rel_matches(rel_w_post, param_env1, s1_post));
            assert(rel_matches(rel_w_post, param_env2, s2_post));
            crate::symbolic::term::lemma_region_invs_hold_eq_mem_local(
                nodes@, regions@, bctx.region_invs@, env_ext, s1, s1_post,
            );
            crate::symbolic::term::lemma_region_invs_hold_eq_mem_local(
                nodes@, regions@, bctx.region_invs@, env_ext, s2, s2_post,
            );
        };
    }
    true
}

// ============================================================================
// 5b. Rule B7b (`Test` / `And` with `Const(0)` operand) & Rule B7a (Mixed `[PubPrefix, SecTail]` Load)
// ============================================================================

proof fn lemma_sync_rw_pub_mem_noop_mov_alu(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    old_regs: Seq<AbsByte>,
    old_flags: SymFlags,
    old_rip: u64,
    new_regs: Seq<AbsByte>,
    new_flags: SymFlags,
    new_rip: u64,
    inst: X86Inst,
    inst_len: u64,
    env: PubEnv,
) -> (env_ext: PubEnv)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_pub_ranges_wf(prs, regions, nodes.len() as int),
        match inst {
            X86Inst::AluBin { dst: RegOrMem::Reg(r), src_op: Operand::Reg(_) | Operand::Imm(_), .. } => r < 16u8,
            X86Inst::Mov { dst: RegOrMem::Reg(r), src_op: Operand::Mem(_), .. } => r < 16u8,
            _ => false,
        },
    ensures
        ({
            let rel_pre = spec_instantiate_rel(nodes, regions, old_regs, old_flags, old_rip, overrides, env);
            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre);
            let env_computed = match rel_step {
                Some(rs) => spec_sync_rw_pub_mem(env, rs.mem),
                None => env,
            };
            let rel_post = spec_instantiate_rel(nodes, regions, new_regs, new_flags, new_rip, overrides, env_ext);
            let rel_w_pre = spec_with_pub_ranges(nodes, regions, prs, env, rel_pre);
            let rel_w_post = spec_with_pub_ranges(nodes, regions, prs, env_ext, rel_post);
            env_ext == env_computed
                && env_ext.vars == env.vars
                && env_ext.pub_mem == env.pub_mem
                && rel_w_post.mem_readable == rel_w_pre.mem_readable
                && rel_w_post.mem_writable == rel_w_pre.mem_writable
                && rel_w_post.mem_sink == rel_w_pre.mem_sink
                && rel_w_post.mem_dma == rel_w_pre.mem_dma
                && rel_w_post.mem == rel_w_pre.mem
                && (forall|r: int| 0 <= r < regions.len() ==> (
                    spec_region_base(nodes, #[trigger] regions[r], env) == spec_region_base(nodes, regions[r], env_ext)
                    && spec_region_len(nodes, regions[r], env) == spec_region_len(nodes, regions[r], env_ext)
                ))
        }),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_alu_bin_ct);
    reveal(spec_step_mov_basic_ct);
    reveal(spec_write_loc_ct);
    reveal(spec_with_pub_ranges);
    let rel_pre = spec_instantiate_rel(nodes, regions, old_regs, old_flags, old_rip, overrides, env);
    let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre);
    let env_ext = match rel_step {
        Some(rs) => {
            assert(rs.mem == rel_pre.mem);
            spec_sync_rw_pub_mem(env, rs.mem)
        }
        None => env,
    };
    let rel_post = spec_instantiate_rel(nodes, regions, new_regs, new_flags, new_rip, overrides, env_ext);
    let rel_w_pre = spec_with_pub_ranges(nodes, regions, prs, env, rel_pre);
    let rel_w_post = spec_with_pub_ranges(nodes, regions, prs, env_ext, rel_post);

    assert forall|r: int| 0 <= r < regions.len() implies
        spec_region_base(nodes, #[trigger] regions[r], env_ext) == spec_region_base(nodes, regions[r], env)
            && spec_region_len(nodes, regions[r], env_ext) == spec_region_len(nodes, regions[r], env)
    by {
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_ext, env);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_ext, env);
    };
    assert forall|a: u64| rel_post.mem[a] == rel_pre.mem[a] by {
        lemma_all_u64_contains(a);
        match rel_step {
            Some(_) => lemma_scan_region_byte_sync_noop(nodes, regions, overrides, env, rel_pre.mem, a, 0),
            None => {}
        }
    };
    assert(rel_post.mem =~= rel_pre.mem);
    assert forall|a: u64| spec_addr_in_pub_ranges(nodes, regions, prs, env_ext, a)
        == spec_addr_in_pub_ranges(nodes, regions, prs, env, a) by {
        reveal(spec_addr_in_pub_ranges);
        assert forall|j: int| 0 <= j < prs.len() implies
            spec_addr_in_pub_range(nodes, regions, #[trigger] prs[j], env_ext, a)
                == spec_addr_in_pub_range(nodes, regions, prs[j], env, a)
        by {
            let _pr = prs[j];
            lemma_eval_node_same_sym(nodes, _pr.off_node as nat, env_ext, env);
            lemma_eval_node_same_sym(nodes, _pr.len_node as nat, env_ext, env);
            let reg = regions[_pr.region_idx as int];
            lemma_eval_node_same_sym(nodes, reg.base_node as nat, env_ext, env);
            lemma_eval_node_same_sym(nodes, reg.len_node as nat, env_ext, env);
        };
    };
    assert forall|a: u64|
        rel_w_post.mem[a] == rel_w_pre.mem[a]
            && rel_w_post.mem_readable[a] == rel_w_pre.mem_readable[a]
            && rel_w_post.mem_writable[a] == rel_w_pre.mem_writable[a]
            && rel_w_post.mem_sink[a] == rel_w_pre.mem_sink[a]
            && rel_w_post.mem_dma[a] == rel_w_pre.mem_dma[a]
    by {
        lemma_all_u64_contains(a);
    };
    assert(rel_w_post.mem =~= rel_w_pre.mem);
    assert(rel_w_post.mem_readable =~= rel_w_pre.mem_readable);
    assert(rel_w_post.mem_writable =~= rel_w_pre.mem_writable);
    assert(rel_w_post.mem_sink =~= rel_w_pre.mem_sink);
    assert(rel_w_post.mem_dma =~= rel_w_pre.mem_dma);
    env_ext
}

pub(crate) fn is_const_zero_word_exec(aw: AbsWord, w: Width) -> (ok: bool)
    ensures
        ok <==> (forall|k: int| 0 <= k < w.spec_bytes() ==> aw.bytes[k] == AbsByte::Const(0u8)),
{
    let wb = w.byte_len();
    let ok0 = matches!(aw.bytes[0], AbsByte::Const(0));
    let ok1 = wb < 2 || matches!(aw.bytes[1], AbsByte::Const(0));
    let ok23 = wb < 4 || (matches!(aw.bytes[2], AbsByte::Const(0)) && matches!(aw.bytes[3], AbsByte::Const(0)));
    let ok47 = wb < 8 || (
        matches!(aw.bytes[4], AbsByte::Const(0))
            && matches!(aw.bytes[5], AbsByte::Const(0))
            && matches!(aw.bytes[6], AbsByte::Const(0))
            && matches!(aw.bytes[7], AbsByte::Const(0))
    );
    ok0 && ok1 && ok23 && ok47
}

proof fn lemma_extract_byte_zero(k: int)
    requires
        0 <= k < 8,
    ensures
        spec_extract_byte(0u64, k) == 0u8,
{
    if k == 0 {
        assert((0u64 & 0xffu64) as u8 == 0u8) by (bit_vector);
    } else if k == 1 {
        assert(((0u64 >> 8u64) & 0xffu64) as u8 == 0u8) by (bit_vector);
    } else if k == 2 {
        assert(((0u64 >> 16u64) & 0xffu64) as u8 == 0u8) by (bit_vector);
    } else if k == 3 {
        assert(((0u64 >> 24u64) & 0xffu64) as u8 == 0u8) by (bit_vector);
    } else if k == 4 {
        assert(((0u64 >> 32u64) & 0xffu64) as u8 == 0u8) by (bit_vector);
    } else if k == 5 {
        assert(((0u64 >> 40u64) & 0xffu64) as u8 == 0u8) by (bit_vector);
    } else if k == 6 {
        assert(((0u64 >> 48u64) & 0xffu64) as u8 == 0u8) by (bit_vector);
    } else {
        assert(((0u64 >> 56u64) & 0xffu64) as u8 == 0u8) by (bit_vector);
    }
}

proof fn lemma_const_zero_word_matches_concrete(
    nodes: Seq<SymNode>,
    aw: AbsWord,
    env: PubEnv,
    param_env: Seq<u8>,
    val: u64,
    w: Width,
)
    requires
        param_env.len() >= 64,
        forall|k: int| 0 <= k < w.spec_bytes() ==> aw.bytes[k] == AbsByte::Const(0u8),
        spec_word_matches_concrete(spec_instantiate_word(nodes, aw, env), param_env, val, w),
    ensures
        (val & spec_width_mask(w)) == 0u64,
{
    let sw = spec_instantiate_word(nodes, aw, env);
    assert(sec_byte_matches(sw.bytes[0], param_env, spec_extract_byte(val, 0)));
    assert(spec_extract_byte(val, 0) == 0u8);
    match w {
        Width::W8 => {
            assert((val & 0xffu64) == 0u64) by (bit_vector) requires ((val & 0xffu64) as u8) == 0u8;
        }
        Width::W16 => {
            assert(sec_byte_matches(sw.bytes[1], param_env, spec_extract_byte(val, 1)));
            assert(spec_extract_byte(val, 1) == 0u8);
            assert((val & 0xffffu64) == 0u64) by (bit_vector)
                requires ((val & 0xffu64) as u8) == 0u8, (((val >> 8u64) & 0xffu64) as u8) == 0u8;
        }
        Width::W32 => {
            assert(sec_byte_matches(sw.bytes[1], param_env, spec_extract_byte(val, 1)));
            assert(sec_byte_matches(sw.bytes[2], param_env, spec_extract_byte(val, 2)));
            assert(sec_byte_matches(sw.bytes[3], param_env, spec_extract_byte(val, 3)));
            assert(spec_extract_byte(val, 1) == 0u8
                && spec_extract_byte(val, 2) == 0u8
                && spec_extract_byte(val, 3) == 0u8);
            assert((val & 0xffff_ffffu64) == 0u64) by (bit_vector)
                requires
                    ((val & 0xffu64) as u8) == 0u8,
                    (((val >> 8u64) & 0xffu64) as u8) == 0u8,
                    (((val >> 16u64) & 0xffu64) as u8) == 0u8,
                    (((val >> 24u64) & 0xffu64) as u8) == 0u8;
        }
        Width::W64 => {
            assert(sec_byte_matches(sw.bytes[1], param_env, spec_extract_byte(val, 1)));
            assert(sec_byte_matches(sw.bytes[2], param_env, spec_extract_byte(val, 2)));
            assert(sec_byte_matches(sw.bytes[3], param_env, spec_extract_byte(val, 3)));
            assert(sec_byte_matches(sw.bytes[4], param_env, spec_extract_byte(val, 4)));
            assert(sec_byte_matches(sw.bytes[5], param_env, spec_extract_byte(val, 5)));
            assert(sec_byte_matches(sw.bytes[6], param_env, spec_extract_byte(val, 6)));
            assert(sec_byte_matches(sw.bytes[7], param_env, spec_extract_byte(val, 7)));
            assert(spec_extract_byte(val, 1) == 0u8
                && spec_extract_byte(val, 2) == 0u8
                && spec_extract_byte(val, 3) == 0u8
                && spec_extract_byte(val, 4) == 0u8
                && spec_extract_byte(val, 5) == 0u8
                && spec_extract_byte(val, 6) == 0u8
                && spec_extract_byte(val, 7) == 0u8);
            assert((val & 0xffff_ffff_ffff_ffffu64) == 0u64) by (bit_vector)
                requires
                    ((val & 0xffu64) as u8) == 0u8,
                    (((val >> 8u64) & 0xffu64) as u8) == 0u8,
                    (((val >> 16u64) & 0xffu64) as u8) == 0u8,
                    (((val >> 24u64) & 0xffu64) as u8) == 0u8,
                    (((val >> 32u64) & 0xffu64) as u8) == 0u8,
                    (((val >> 40u64) & 0xffu64) as u8) == 0u8,
                    (((val >> 48u64) & 0xffu64) as u8) == 0u8,
                    (((val >> 56u64) & 0xffu64) as u8) == 0u8;
        }
    }
}

proof fn lemma_alu_zero_and_test(
    op: AluOp,
    w: Width,
    va: u64,
    vb: u64,
    cf_in: bool,
    df_in: bool,
)
    requires
        op == AluOp::Test || op == AluOp::And,
        (va & spec_width_mask(w)) == 0u64 || (vb & spec_width_mask(w)) == 0u64,
    ensures
        ({
            let (res, f_out) = spec_compute_alu(op, w, va, vb, cf_in, df_in);
            res == 0u64
                && !f_out.cf
                && f_out.pf == spec_parity8(0u8)
                && f_out.pf
                && f_out.zf
                && !f_out.sf
                && !f_out.of
                && f_out.df == df_in
        }),
{
    reveal(spec_compute_alu);
    let mask = spec_width_mask(w);
    let sb = spec_width_sign_bit(w);
    let ua = va & mask;
    let ub = vb & mask;
    assert((ua & ub) == 0u64) by (bit_vector) requires ua == 0u64 || ub == 0u64;
    assert((0u64 & sb) == 0u64) by (bit_vector);
    assert(spec_extract_byte(0u64, 0) == 0u8) by (bit_vector);
    assert((0u8 ^ (0u8 >> 4u8)) == 0u8) by (bit_vector);
    assert((0u8 ^ (0u8 >> 2u8)) == 0u8) by (bit_vector);
    assert((0u8 ^ (0u8 >> 1u8)) == 0u8) by (bit_vector);
    assert((0u8 & 1u8) == 0u8) by (bit_vector);
    assert(spec_parity8(0u8));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_eval_alu_zero_single(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    bin_op: AluOp,
    width: Width,
    has_rex: bool,
    r1: u8,
    src_op: Operand,
)
    requires
        s.regs.len() == 128,
        inst == (X86Inst::AluBin { bin_op, width, has_rex, dst: RegOrMem::Reg(r1), src_op }),
        bin_op == AluOp::Test || bin_op == AluOp::And,
        r1 < 16u8,
        match src_op {
            Operand::Reg(r2) => r2 < 16u8,
            Operand::Imm(_) => true,
            Operand::Mem(_) => false,
        },
        (spec_read_reg_concrete(s.regs, r1, width, has_rex) & spec_width_mask(width)) == 0u64
            || (spec_read_operand_concrete(s, src_op, width, has_rex, s.rip.wrapping_add(inst_len)).unwrap().0 & spec_width_mask(width)) == 0u64,
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        ({
            let (s_post, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            let fallthrough = s.rip.wrapping_add(inst_len);
            obs == (SpecObs { mem_read: None, mem_write: None, ..spec_obs_base(s.rip, fallthrough) })
                && s_post.regs == (if bin_op == AluOp::And {
                    spec_write_reg_concrete(s.regs, r1, width, has_rex, 0u64)
                } else {
                    s.regs
                })
                && !s_post.flags.cf
                && s_post.flags.pf
                && s_post.flags.zf
                && !s_post.flags.sf
                && !s_post.flags.of
                && s_post.flags.df == s.flags.df
                && s_post.if_flag == s.if_flag
                && s_post.rip == fallthrough
                && s_post.mem == s.mem
                && s_post.mem_readable == s.mem_readable
                && s_post.mem_writable == s.mem_writable
                && s_post.mem_sink == s.mem_sink
                && s_post.mem_dma == s.mem_dma
                && s_post.irq_handler_rip == s.irq_handler_rip
                && s_post.ymm == s.ymm
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_alu_bin_spec);
    reveal(spec_write_loc_concrete);
    let fallthrough = s.rip.wrapping_add(inst_len);
    let va = spec_read_reg_concrete(s.regs, r1, width, has_rex);
    let (vb, _mr) = spec_read_operand_concrete(s, src_op, width, has_rex, fallthrough).unwrap();
    lemma_alu_zero_and_test(bin_op, width, va, vb, s.flags.cf, s.flags.df);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_step_m3_alu_zero_pair(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    orig_core: SymCoreState,
    post_core: SymCoreState,
    old_ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    region_invs: Seq<RegionValInv>,
    cur_var: u16,
    inst: X86Inst,
    inst_len: u64,
    r1: u8,
    width: Width,
    has_rex: bool,
    src_op: Operand,
    aw_dst: AbsWord,
    aw_src: AbsWord,
    dst_is_zero: bool,
    src_is_zero: bool,
    zero_w: AbsWord,
    env: PubEnv,
    ext: ExtStepInput,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_region_invs_basic_wf(region_invs, regions, nodes),
        spec_pub_ranges_wf(old_prs, regions, nodes.len() as int),
        spec_abs_regs_wf(orig_core.regs@, nodes.len() as int),
        spec_sym_flags_wf(orig_core.flags, nodes.len() as int),
        match inst {
            X86Inst::AluBin {
                bin_op,
                width: w_i,
                has_rex: hr_i,
                dst: RegOrMem::Reg(dst_r),
                src_op: src_i,
            } => (bin_op == AluOp::Test || bin_op == AluOp::And)
                && w_i == width
                && hr_i == has_rex
                && dst_r == r1
                && src_i == src_op
                && r1 < 16u8
                && match src_op {
                    Operand::Reg(r2) => r2 < 16u8
                        && (forall|n_s: Seq<SymNode>, e_s: PubEnv|
                            #[trigger] spec_instantiate_word(n_s, aw_src, e_s)
                                == spec_read_reg_rel(spec_instantiate_regs(n_s, orig_core.regs@, e_s), r2, width, has_rex)),
                    Operand::Imm(imm) => (src_is_zero ==> (imm & spec_width_mask(width)) == 0u64),
                    Operand::Mem(_) => false,
                },
            _ => false,
        },
        forall|n_s: Seq<SymNode>, e_s: PubEnv|
            #[trigger] spec_instantiate_word(n_s, aw_dst, e_s)
                == spec_read_reg_rel(spec_instantiate_regs(n_s, orig_core.regs@, e_s), r1, width, has_rex),
        dst_is_zero ==> (forall|k: int| 0 <= k < width.spec_bytes() ==> aw_dst.bytes[k] == AbsByte::Const(0u8)),
        src_is_zero ==> match src_op {
            Operand::Reg(_) => (forall|k: int| 0 <= k < width.spec_bytes() ==> aw_src.bytes[k] == AbsByte::Const(0u8)),
            Operand::Imm(imm) => (imm & spec_width_mask(width)) == 0u64,
            Operand::Mem(_) => false,
        },
        dst_is_zero || src_is_zero,
        forall|k: int| 0 <= k < 8 ==> zero_w.bytes[k] == AbsByte::Const(0u8),
        match inst {
            X86Inst::AluBin { bin_op: AluOp::And, .. } =>
                forall|n_s: Seq<SymNode>, e_s: PubEnv|
                    #[trigger] spec_instantiate_regs(n_s, post_core.regs@, e_s)
                        == spec_write_reg_rel(
                            spec_instantiate_regs(n_s, orig_core.regs@, e_s),
                            r1, width, has_rex, spec_instantiate_word(n_s, zero_w, e_s),
                        ),
            _ => post_core.regs@ == orig_core.regs@,
        },
        post_core.flags == (SymFlags {
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Const(true),
            af: AbsFlag::Secret,
            zf: AbsFlag::Const(true),
            sf: AbsFlag::Const(false),
            of: AbsFlag::Const(false),
            df: orig_core.flags.df,
            if_flag: orig_core.flags.if_flag,
        }),
        post_core.rip == orig_core.rip.wrapping_add(inst_len),
        rel_matches(
            spec_with_pub_ranges(
                nodes, regions, old_prs, env,
                spec_instantiate_rel(nodes, regions, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
            ),
            param_env1, s1,
        ),
        rel_matches(
            spec_with_pub_ranges(
                nodes, regions, old_prs, env,
                spec_instantiate_rel(nodes, regions, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
            ),
            param_env2, s2,
        ),
        spec_region_invs_hold(nodes, regions, region_invs, env, s1),
        spec_region_invs_hold(nodes, regions, region_invs, env, s2),
    ensures
        ({
            let env_ext = spec_m3_post_env(
                nodes, regions, orig_core, old_ovs, cur_var, cur_var, None, None,
                inst, inst_len, ext, env,
            );
            let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
            let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
            let rel_post = spec_instantiate_rel(nodes, regions, post_core.regs@, post_core.flags, post_core.rip, old_ovs, env_ext);
            let rel_w_post = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post);
            opt1.is_some()
                && opt2.is_some()
                && opt1.unwrap().1 == opt2.unwrap().1
                && opt1.unwrap().0.rip == post_core.rip
                && opt2.unwrap().0.rip == post_core.rip
                && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                && spec_region_invs_hold(nodes, regions, region_invs, env_ext, opt1.unwrap().0)
                && spec_region_invs_hold(nodes, regions, region_invs, env_ext, opt2.unwrap().0)
                && opt1.unwrap().0.mem == s1.mem
                && opt2.unwrap().0.mem == s2.mem
        }),
{
    reveal(spec_with_pub_ranges);
    let (bin_op, has_rex_unused) = match inst {
        X86Inst::AluBin { bin_op, has_rex: hr, .. } => (bin_op, hr),
        _ => (AluOp::Test, has_rex),
    };
    let _ = has_rex_unused;
    assert(s1.regs.len() == 128 && s2.regs.len() == 128);
    let rel_pre = spec_instantiate_rel(nodes, regions, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env);
    let rel_w_pre = spec_with_pub_ranges(nodes, regions, old_prs, env, rel_pre);
    lemma_with_pub_ranges_subsumes_base(nodes, regions, old_prs, env, rel_pre);
    lemma_rel_subsumes_matches(rel_pre, rel_w_pre, param_env1, s1);
    lemma_rel_subsumes_matches(rel_pre, rel_w_pre, param_env2, s2);
    let env_ext = lemma_sync_rw_pub_mem_noop_mov_alu(
        nodes, regions, old_ovs, old_prs,
        orig_core.regs@, orig_core.flags, orig_core.rip,
        post_core.regs@, post_core.flags, post_core.rip,
        inst, inst_len, env,
    );
    let rel_post = spec_instantiate_rel(nodes, regions, post_core.regs@, post_core.flags, post_core.rip, old_ovs, env_ext);
    let rel_w_post = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post);
    lemma_region_invs_hold_region_eq(nodes, regions, region_invs, env, env_ext, s1);
    lemma_region_invs_hold_region_eq(nodes, regions, region_invs, env, env_ext, s2);
    assert forall|i: int| 0 <= i < 128 implies
        #[trigger] spec_instantiate_regs(nodes, orig_core.regs@, env_ext)[i] == rel_pre.regs[i]
    by {
        match orig_core.regs@[i] {
            AbsByte::PubExpr { node, .. } => {
                lemma_eval_node_same_sym(nodes, node as nat, env_ext, env);
            }
            _ => {}
        }
    };
    assert(spec_instantiate_regs(nodes, orig_core.regs@, env_ext) =~= rel_pre.regs);

    let va1 = spec_read_reg_concrete(s1.regs, r1, width, has_rex);
    let va2 = spec_read_reg_concrete(s2.regs, r1, width, has_rex);
    let fallthrough = orig_core.rip.wrapping_add(inst_len);
    let (vb1, _mr1) = spec_read_operand_concrete(s1, src_op, width, has_rex, fallthrough).unwrap();
    let (vb2, _mr2) = spec_read_operand_concrete(s2, src_op, width, has_rex, fallthrough).unwrap();
    if dst_is_zero {
        lemma_read_reg_rel_sound(rel_pre, param_env1, s1, r1, width, has_rex);
        lemma_read_reg_rel_sound(rel_pre, param_env2, s2, r1, width, has_rex);
        lemma_const_zero_word_matches_concrete(nodes, aw_dst, env, param_env1, va1, width);
        lemma_const_zero_word_matches_concrete(nodes, aw_dst, env, param_env2, va2, width);
    } else {
        match src_op {
            Operand::Reg(r2) => {
                lemma_read_reg_rel_sound(rel_pre, param_env1, s1, r2, width, has_rex);
                lemma_read_reg_rel_sound(rel_pre, param_env2, s2, r2, width, has_rex);
                lemma_const_zero_word_matches_concrete(nodes, aw_src, env, param_env1, vb1, width);
                lemma_const_zero_word_matches_concrete(nodes, aw_src, env, param_env2, vb2, width);
            }
            Operand::Imm(imm) => {
                let mask = spec_width_mask(width);
                assert(vb1 == (imm & mask) && vb2 == (imm & mask));
                assert((vb1 & mask) == 0u64 && (vb2 & mask) == 0u64) by (bit_vector)
                    requires vb1 == (imm & mask), vb2 == (imm & mask), (imm & mask) == 0u64;
            }
            Operand::Mem(_) => {}
        }
    }
    lemma_eval_alu_zero_single(inst, inst_len, ext, s1, bin_op, width, has_rex, r1, src_op);
    lemma_eval_alu_zero_single(inst, inst_len, ext, s2, bin_op, width, has_rex, r1, src_op);
    let s1_post = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
    let s2_post = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
    let sw_zero = spec_instantiate_word(nodes, zero_w, env_ext);
    assert forall|k: int| 0 <= k < width.spec_bytes() implies
        sec_byte_matches(#[trigger] sw_zero.bytes[k], param_env1, spec_extract_byte(0u64, k))
        && sec_byte_matches(sw_zero.bytes[k], param_env2, spec_extract_byte(0u64, k))
    by {
        lemma_extract_byte_zero(k);
    };
    if bin_op == AluOp::And {
        assert(rel_post.regs == spec_write_reg_rel(rel_pre.regs, r1, width, has_rex, sw_zero));
        lemma_write_reg_rel_sound(rel_pre.regs, param_env1, s1.regs, r1, width, has_rex, sw_zero, 0u64);
        lemma_write_reg_rel_sound(rel_pre.regs, param_env2, s2.regs, r1, width, has_rex, sw_zero, 0u64);
    } else {
        assert(rel_post.regs == rel_pre.regs);
    }
    if let AbsFlag::Sym(n) = orig_core.flags.df {
        lemma_eval_node_same_sym(nodes, n as nat, env_ext, env);
    }
    if let AbsFlag::Sym(n) = orig_core.flags.if_flag {
        lemma_eval_node_same_sym(nodes, n as nat, env_ext, env);
    }
    assert(rel_post.flags.df == rel_pre.flags.df);
    assert(rel_post.if_flag == rel_pre.if_flag);
    assert(flags_match(rel_post.flags, s1_post.flags));
    assert(flags_match(rel_post.flags, s2_post.flags));
    assert(sec_bit_matches(rel_post.if_flag, s1_post.if_flag));
    assert(sec_bit_matches(rel_post.if_flag, s2_post.if_flag));
    assert(s1_post.rip == post_core.rip && s2_post.rip == post_core.rip && rel_post.rip == post_core.rip);
    assert(eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().1
        == eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().1);
    assert(s1_post.mem == s1.mem && s2_post.mem == s2.mem);
    assert(s1_post.mem_readable == s1.mem_readable && s2_post.mem_readable == s2.mem_readable);
    assert(s1_post.mem_writable == s1.mem_writable && s2_post.mem_writable == s2.mem_writable);
    assert(s1_post.mem_sink == s1.mem_sink && s2_post.mem_sink == s2.mem_sink);
    assert(s1_post.mem_dma == s1.mem_dma && s2_post.mem_dma == s2.mem_dma);
    assert(s1_post.irq_handler_rip == s1.irq_handler_rip && s2_post.irq_handler_rip == s2.irq_handler_rip);
    assert(s1_post.ymm == s1.ymm && s2_post.ymm == s2.ymm);
    assert(rel_w_post.regs == rel_post.regs) by { reveal(spec_with_pub_ranges); };
    assert(rel_w_post.flags == rel_post.flags);
    assert(rel_w_post.if_flag == rel_post.if_flag);
    assert(rel_w_post.rip == rel_post.rip);
    assert(rel_w_post.ymm == None) by { reveal(spec_with_pub_ranges); };
    assert(rel_w_post.irq_handler_rip == rel_w_pre.irq_handler_rip);
    assert(rel_matches(rel_w_post, param_env1, s1_post)) by {
        reveal(spec_with_pub_ranges);
    };
    assert(rel_matches(rel_w_post, param_env2, s2_post)) by {
        reveal(spec_with_pub_ranges);
    };
    crate::symbolic::term::lemma_region_invs_hold_eq_mem_local(nodes, regions, region_invs, env_ext, s1, s1_post);
    crate::symbolic::term::lemma_region_invs_hold_eq_mem_local(nodes, regions, region_invs, env_ext, s2, s2_post);
}

/// **Rule B7b**: M3 step for `AluOp::Test` / `AluOp::And` on `Reg(r1)` vs `Reg(r2) | Imm(imm)`
/// when at least one operand is provably `Const(0)` across all byte lanes of `width`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) fn step_m3_alu_zero_exec(
    nodes: &[SymNode],
    regions: &[MemRegionSpec],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: u16,
    bound_load: &mut Option<FreshLoadBind>,
    used_pub_r_idx: &mut Option<u8>,
    inst: X86Inst,
    inst_len: u64,
    m3_inst: &M3InstCert<'_>,
) -> (ok: bool)
    requires
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        *old(bound_load) == None,
        m3_inst.pub_range_load.is_none(),
        m3_inst.pub_range_write.is_none(),
        match inst {
            X86Inst::AluBin {
                bin_op,
                width: _,
                has_rex: _,
                dst: RegOrMem::Reg(r1),
                src_op,
            } => (bin_op == AluOp::Test || bin_op == AluOp::And)
                && r1 < 16u8
                && match src_op {
                    Operand::Reg(r2) => r2 < 16u8,
                    Operand::Imm(_) => true,
                    Operand::Mem(_) => false,
                },
            _ => false,
        },
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(ov_len) == *old(ov_len)
            && *final(pr_len) == *old(pr_len)
            && final(overrides)@.subrange(0, *final(ov_len) as int) == old(overrides)@.subrange(0, *old(ov_len) as int)
            && final(pub_ranges)@.subrange(0, *final(pr_len) as int) == old(pub_ranges)@.subrange(0, *old(pr_len) as int)
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && *final(bound_load) == None
            && *final(used_pub_r_idx) == None
            && (forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    eval_inst_ext_spec(inst, inst_len, ext, s1),
                    eval_inst_ext_spec(inst, inst_len, ext, s2),
                    spec_m3_post_env(
                        nodes@, regions@, *old(core),
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        cur_var, cur_var, *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env1,
                        s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env2,
                        s2,
                    )
                ]
                ({
                    let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let old_prs = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
                    let post_prs = final(pub_ranges)@.subrange(0, *final(pr_len) as int);
                    let env_ext = spec_m3_post_env(
                        nodes@, regions@, *old(core), old_ovs,
                        cur_var, cur_var, *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    );
                    (rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env1,
                            s1,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env2,
                            s2,
                        )
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2))
                    ==> ({
                        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                        let post_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, post_ovs, env_ext,
                        );
                        let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
                        opt1.is_some()
                            && opt2.is_some()
                            && opt1.unwrap().1 == opt2.unwrap().1
                            && opt1.unwrap().0.rip == final(core).rip
                            && opt2.unwrap().0.rip == final(core).rip
                            && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                            && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                            && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt1.unwrap().0)
                            && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt2.unwrap().0)
                            && opt1.unwrap().0.mem == s1.mem
                            && opt2.unwrap().0.mem == s2.mem
                    })
                }))
        ),
{
    let ghost orig_core = *core;
    let X86Inst::AluBin { bin_op, width, has_rex, dst: RegOrMem::Reg(r1), src_op } = inst else {
        return false;
    };
    let aw_dst = read_reg_abs_exec(&core.regs, r1, width, has_rex, Ghost(nodes@.len() as int));
    let dst_is_zero = is_const_zero_word_exec(aw_dst, width);
    let zero_w = AbsWord { bytes: [AbsByte::Const(0u8); 8] };
    let (src_is_zero, aw_src) = match src_op {
        Operand::Reg(r2) => {
            let aw_s = read_reg_abs_exec(&core.regs, r2, width, has_rex, Ghost(nodes@.len() as int));
            (is_const_zero_word_exec(aw_s, width), aw_s)
        }
        Operand::Imm(imm) => ((imm & width_mask(width)) == 0, zero_w),
        Operand::Mem(_) => (false, zero_w),
    };
    if !dst_is_zero && !src_is_zero {
        return false;
    }

    if matches!(bin_op, AluOp::And) {
        write_reg_abs_exec(&mut core.regs, r1, width, has_rex, zero_w, Ghost(nodes@.len() as int));
    }
    core.flags = SymFlags {
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Const(true),
        af: AbsFlag::Secret,
        zf: AbsFlag::Const(true),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    core.rip = core.rip.wrapping_add(inst_len);
    *bound_load = None;
    *used_pub_r_idx = None;

    proof {
        let old_ovs = overrides@.subrange(0, *ov_len as int);
        let old_prs = pub_ranges@.subrange(0, *pr_len as int);
        assert forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            #![trigger
                eval_inst_ext_spec(inst, inst_len, ext, s1),
                eval_inst_ext_spec(inst, inst_len, ext, s2),
                spec_m3_post_env(
                    nodes@, regions@, orig_core, old_ovs, cur_var, cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
                    ),
                    param_env1, s1,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
                    ),
                    param_env2, s2,
                )
            ]
            ({
                let rel_w_pre = spec_with_pub_ranges(
                    nodes@, regions@, old_prs, env,
                    spec_instantiate_rel(nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
                );
                rel_matches(rel_w_pre, param_env1, s1)
                    && rel_matches(rel_w_pre, param_env2, s2)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2)
            })
            implies ({
                let env_ext = spec_m3_post_env(
                    nodes@, regions@, orig_core, old_ovs, cur_var, cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                );
                let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                let rel_post = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, old_ovs, env_ext);
                let rel_w_post = spec_with_pub_ranges(nodes@, regions@, old_prs, env_ext, rel_post);
                opt1.is_some()
                    && opt2.is_some()
                    && opt1.unwrap().1 == opt2.unwrap().1
                    && opt1.unwrap().0.rip == core.rip
                    && opt2.unwrap().0.rip == core.rip
                    && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                    && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt1.unwrap().0)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt2.unwrap().0)
                    && opt1.unwrap().0.mem == s1.mem
                    && opt2.unwrap().0.mem == s2.mem
            })
        by {
            lemma_step_m3_alu_zero_pair(
                nodes@, regions@, orig_core, *core, old_ovs, old_prs, bctx.region_invs@,
                cur_var, inst, inst_len, r1, width, has_rex, src_op,
                aw_dst, aw_src, dst_is_zero, src_is_zero, zero_w,
                env, ext, param_env1, param_env2, s1, s2,
            );
        };
    }
    true
}


#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_step_m3_mixed_pub_prefix_load_bind_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    steps: Seq<VerifiedStep>,
    old_ovs: Seq<TrackedMemByte>,
    reg: MemRegionSpec,
    r_idx: u8,
    width: Width,
    pub_w: Width,
    c_off: u32,
    mc: MemAccessCert,
    flb: FreshLoadBind,
    env: PubEnv,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_overrides_default_compat(regions, old_ovs),
        (r_idx as int) < regions.len(),
        regions[r_idx as int] == reg,
        spec_region_uses_overrides(reg.kind),
        mc.region_idx == r_idx,
        mc.const_off == Some(c_off),
        c_off <= u32::MAX - 8,
        flb.addr_node == mc.addr_node,
        flb.region_idx == r_idx,
        flb.width == pub_w,
        pub_w.spec_bytes() <= width.spec_bytes(),
        forall|k: int| 0 <= k < pub_w.spec_bytes() ==> #[trigger] spec_region_default_is_pub(reg.default_class, (c_off as int) + k),
        spec_steps_hold_prefix(nodes, steps, steps.len() as int, env),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        spec_mem_access_valid(nodes, regions, width, mc, env),
    ensures
        ({
            let rbase = spec_region_base(nodes, reg, env);
            let rlen = spec_region_len(nodes, reg, env);
            let ea = spec_eval_node(nodes, flb.addr_node as nat, env);
            (ea as int) + flb.width.spec_bytes() <= (u64::MAX as int) + 1
                && (forall|k: int| 0 <= k < flb.width.spec_bytes() ==> (
                    spec_region_contains(rbase, rlen, #[trigger] ((ea + k) as u64))
                    && ({
                        let sb = spec_scan_region_byte(nodes, regions, old_ovs, env, (ea + k) as u64, 0);
                        sb == SecByte::Public(spec_pub_byte_or_zero(sb))
                    })
                ))
        }),
{
    assert(spec_region_wf(reg, nodes.len() as int));
    let rbase = spec_region_base(nodes, reg, env);
    let rlen = spec_region_len(nodes, reg, env);
    let ea = spec_eval_node(nodes, mc.addr_node as nat, env);
    let off = (ea as int) - (rbase as int);
    assert(spec_region_contains(rbase, rlen, (ea + 0) as u64));
    assert((ea + 0) as u64 == ea);
    let last_k = width.spec_bytes() - 1;
    assert(spec_region_contains(rbase, rlen, (ea + last_k) as u64));
    assert(((ea + last_k) as u64) as int == (ea as int) + last_k);
    assert(off + width.spec_bytes() <= (rlen as int));
    assert forall|k: int| 0 <= k < pub_w.spec_bytes() implies (
        spec_region_contains(rbase, rlen, #[trigger] ((ea + k) as u64))
        && ({
            let sb = spec_scan_region_byte(nodes, regions, old_ovs, env, (ea + k) as u64, 0);
            sb == SecByte::Public(spec_pub_byte_or_zero(sb))
        })
    ) by {
        let ak = (ea + k) as u64;
        assert((ak as int) - (rbase as int) == off + k);
        lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, old_ovs, env, r_idx as int, ak, 0);
        assert(off + k == (c_off as int) + k);
        assert(spec_region_default_is_pub(reg.default_class, off + k));
        lemma_region_one_byte_default_pub_is_public(nodes, regions, r_idx, old_ovs, env, ak);
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_eval_mov_load_single(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
    dr: u8,
    width: Width,
    has_rex: bool,
    ma: MemAddr,
    ea: u64,
    val: u64,
)
    requires
        s.regs.len() == 128,
        inst == (X86Inst::Mov { width, has_rex, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(ma) }),
        dr < 16u8,
        spec_eval_addr_concrete(s, ma, s.rip.wrapping_add(inst_len)) == Some(ea),
        spec_read_mem_concrete(s, ea, width) == Some(val),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        ({
            let (s_post, obs) = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap();
            let fallthrough = s.rip.wrapping_add(inst_len);
            obs == (SpecObs { mem_read: Some((ea, spec_width_u8(width))), mem_write: None, ..spec_obs_base(s.rip, fallthrough) })
                && s_post.regs == spec_write_reg_concrete(s.regs, dr, width, has_rex, val)
                && s_post.flags == s.flags
                && s_post.if_flag == s.if_flag
                && s_post.rip == fallthrough
                && s_post.mem == s.mem
                && s_post.mem_readable == s.mem_readable
                && s_post.mem_writable == s.mem_writable
                && s_post.mem_sink == s.mem_sink
                && s_post.mem_dma == s.mem_dma
                && s_post.irq_handler_rip == s.irq_handler_rip
                && s_post.ymm == s.ymm
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    reveal(eval_mov_basic_spec);
    reveal(spec_write_loc_concrete);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_mixed_pub_prefix_load_state_read(
    rel_w_ld: SpecRelState,
    param_env: Seq<u8>,
    s: SpecConcreteState,
    ea: u64,
    width: Width,
    pub_w: Width,
    bound_val: u64,
    sw_reg: SecWord,
)
    requires
        rel_matches(rel_w_ld, param_env, s),
        pub_w.spec_bytes() <= width.spec_bytes(),
        (ea as int) + width.spec_bytes() <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < width.spec_bytes() ==> #[trigger] rel_w_ld.mem_readable[(ea + k) as u64],
        forall|k: int| 0 <= k < pub_w.spec_bytes() ==>
            #[trigger] rel_w_ld.mem[(ea + k) as u64] == SecByte::Public(spec_extract_byte(bound_val, k)),
        forall|k: int| 0 <= k < pub_w.spec_bytes() ==>
            sw_reg.bytes[k] == SecByte::Public(spec_extract_byte(bound_val, k)),
        forall|k: int| pub_w.spec_bytes() <= k < width.spec_bytes() ==>
            sw_reg.bytes[k] == SecByte::Secret,
    ensures
        spec_read_mem_concrete(s, ea, width).is_some(),
        ({
            let val = spec_read_mem_concrete(s, ea, width).unwrap();
            forall|k: int| 0 <= k < width.spec_bytes() ==>
                sec_byte_matches(#[trigger] sw_reg.bytes[k], param_env, spec_extract_byte(val, k))
        }),
{
    reveal(spec_read_mem_rel);
    reveal(spec_read_mem_concrete);
    lemma_trigger_mem_readable_8(rel_w_ld.mem_readable, ea, width);
    let sw_mem = spec_read_mem_rel(rel_w_ld, ea, width).unwrap();
    lemma_read_mem_rel_sound(rel_w_ld, param_env, s, ea, width, sw_mem);
    let val = spec_read_mem_concrete(s, ea, width).unwrap();
    assert forall|k: int| 0 <= k < width.spec_bytes() implies
        sec_byte_matches(#[trigger] sw_reg.bytes[k], param_env, spec_extract_byte(val, k))
    by {
        if k < pub_w.spec_bytes() {
            let ak = (ea + k) as u64;
            lemma_all_u64_contains(ak);
            assert(sw_mem.bytes[k] == rel_w_ld.mem[ak]);
            assert(sw_mem.bytes[k] == sw_reg.bytes[k]);
            assert(sec_byte_matches(sw_mem.bytes[k], param_env, spec_extract_byte(val, k)));
        } else {
            assert(sw_reg.bytes[k] == SecByte::Secret);
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_mixed_pub_prefix_load_bytes(
    nodes: Seq<SymNode>,
    num_vars: u16,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    orig_core: SymCoreState,
    old_ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    r_idx: u8,
    reg: MemRegionSpec,
    c_off: u32,
    width: Width,
    pub_w: Width,
    fv: u16,
    vn: u16,
    aw: AbsWord,
    env_ld: PubEnv,
    env_ext: PubEnv,
    ea: u64,
)
    requires
        spec_nodes_wf(nodes, num_vars as int),
        spec_regions_wf(regions, nodes.len() as int),
        spec_overrides_wf(old_ovs, regions.len() as int, nodes.len() as int),
        spec_overrides_default_compat(regions, old_ovs),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_ld),
        width.spec_bytes() >= 2,
        pub_w.spec_bytes() <= 4 && pub_w.spec_bytes() <= width.spec_bytes(),
        (r_idx as int) < regions.len(),
        regions[r_idx as int] == reg,
        spec_region_uses_overrides(reg.kind),
        c_off <= u32::MAX - 8,
        (vn as int) < nodes.len(),
        nodes[vn as int] == SymNode::Var(fv),
        (fv as int) < env_ld.vars.len(),
        (fv as int) < env_ext.vars.len(),
        env_ext.vars[fv as int] == env_ld.vars[fv as int],
        env_ld.vars[fv as int] == spec_mem_pub_word_at(nodes, regions, old_ovs, env_ld, ea, pub_w),
        forall|k: int| 0 <= k < pub_w.spec_bytes() ==> (
            aw.bytes[k] == (AbsByte::PubExpr { node: vn, byte_idx: k as u8 })
            && spec_region_default_is_pub(reg.default_class, (c_off as int) + k)
        ),
        forall|k: int| pub_w.spec_bytes() <= k < 8 ==> aw.bytes[k] == AbsByte::Secret,
        spec_region_contains(spec_region_base(nodes, reg, env_ld), spec_region_len(nodes, reg, env_ld), ea),
        spec_region_contains(
            spec_region_base(nodes, reg, env_ld),
            spec_region_len(nodes, reg, env_ld),
            (ea + width.spec_bytes() - 1) as u64,
        ),
        (ea as int) - (spec_region_base(nodes, reg, env_ld) as int) == (c_off as int),
        (ea as int) + width.spec_bytes() <= (u64::MAX as int) + 1,
    ensures
        ({
            let rel_pre_ld = spec_instantiate_rel(nodes, regions, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env_ld);
            let rel_w_ld = spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld);
            let bound_val = env_ld.vars[fv as int];
            let sw_reg = spec_instantiate_word(nodes, aw, env_ext);
            (forall|k: int| 0 <= k < width.spec_bytes() ==> (
                #[trigger] rel_pre_ld.mem_readable[(ea + k) as u64]
                && rel_w_ld.mem_readable[(ea + k) as u64]
            ))
            && (forall|k: int| 0 <= k < pub_w.spec_bytes() ==> (
                #[trigger] rel_w_ld.mem[(ea + k) as u64] == SecByte::Public(spec_extract_byte(bound_val, k))
                && sw_reg.bytes[k] == SecByte::Public(spec_extract_byte(bound_val, k))
            ))
            && (forall|k: int| pub_w.spec_bytes() <= k < width.spec_bytes() ==>
                sw_reg.bytes[k] == SecByte::Secret)
        }),
{
    let rel_pre_ld = spec_instantiate_rel(nodes, regions, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env_ld);
    let rel_w_ld = spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld);
    let rbase = spec_region_base(nodes, reg, env_ld);
    let rlen = spec_region_len(nodes, reg, env_ld);
    assert(spec_region_wf(reg, nodes.len() as int));
    assert forall|k: int| 0 <= k < width.spec_bytes() implies (
        #[trigger] rel_pre_ld.mem_readable[(ea + k) as u64]
        && rel_w_ld.mem_readable[(ea + k) as u64]
    ) by {
        let ak = (ea + k) as u64;
        lemma_all_u64_contains(ak);
        assert(spec_region_contains(rbase, rlen, ak));
        assert(spec_region_addr_readable(nodes, regions, env_ld, ak));
        reveal(spec_with_pub_ranges);
    };

    assert(spec_eval_node(nodes, vn as nat, env_ext) == env_ld.vars[fv as int]) by {
        reveal(spec_eval_node);
    };
    let nb = pub_w.spec_bytes();
    assert((ea + 0) as u64 == ea);
    let b0 = spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, old_ovs, env_ld, ea, 0));
    let b1 = if nb >= 2 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, old_ovs, env_ld, (ea + 1) as u64, 0)) } else { 0u8 };
    let b2 = if nb >= 4 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, old_ovs, env_ld, (ea + 2) as u64, 0)) } else { 0u8 };
    let b3 = if nb >= 4 { spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, old_ovs, env_ld, (ea + 3) as u64, 0)) } else { 0u8 };
    let bound_val = env_ld.vars[fv as int];
    assert(bound_val == spec_pack_u64(b0, b1, b2, b3, 0u8, 0u8, 0u8, 0u8));
    lemma_pack_extract_roundtrip(b0, b1, b2, b3, 0u8, 0u8, 0u8, 0u8);

    let off_ld = (ea as int) - (rbase as int);
    let sw_reg = spec_instantiate_word(nodes, aw, env_ext);
    assert forall|k: int| 0 <= k < nb implies (
        #[trigger] rel_w_ld.mem[(ea + k) as u64] == SecByte::Public(spec_extract_byte(bound_val, k))
        && sw_reg.bytes[k] == SecByte::Public(spec_extract_byte(bound_val, k))
    ) by {
        let ak = (ea + k) as u64;
        lemma_all_u64_contains(ak);
        lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, old_ovs, env_ld, r_idx as int, ak, 0);
        assert(spec_region_default_is_pub(reg.default_class, off_ld + k));
        lemma_region_one_byte_default_pub_is_public(nodes, regions, r_idx, old_ovs, env_ld, ak);
        assert(rel_pre_ld.mem[ak]
            == SecByte::Public(spec_pub_byte_or_zero(spec_scan_region_byte(nodes, regions, old_ovs, env_ld, ak, 0))));
        assert(rel_w_ld.mem[ak] == rel_pre_ld.mem[ak]) by { reveal(spec_with_pub_ranges); };
        if k == 0 {
            assert(spec_extract_byte(bound_val, 0) == b0);
        } else if k == 1 {
            assert(spec_extract_byte(bound_val, 1) == b1);
        } else if k == 2 {
            assert(spec_extract_byte(bound_val, 2) == b2);
        } else {
            assert(k == 3);
            assert(spec_extract_byte(bound_val, 3) == b3);
        }
    };
    assert forall|k: int| nb <= k < width.spec_bytes() implies sw_reg.bytes[k] == SecByte::Secret by {
        assert(aw.bytes[k] == AbsByte::Secret);
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_mixed_pub_prefix_load_env_ext_core(
    nodes: Seq<SymNode>,
    orig_core: SymCoreState,
    post_core: SymCoreState,
    env_ld: PubEnv,
    env_ext: PubEnv,
)
    requires
        env_ext.vars == env_ld.vars,
        env_ext.pub_mem == env_ld.pub_mem,
        post_core.flags == orig_core.flags,
    ensures
        spec_instantiate_regs(nodes, orig_core.regs@, env_ext) == spec_instantiate_regs(nodes, orig_core.regs@, env_ld),
        spec_instantiate_flags(nodes, post_core.flags, env_ext) == spec_instantiate_flags(nodes, orig_core.flags, env_ld),
        spec_instantiate_flag(nodes, post_core.flags.if_flag, env_ext) == spec_instantiate_flag(nodes, orig_core.flags.if_flag, env_ld),
{
    assert forall|i: int| 0 <= i < 128 implies
        #[trigger] spec_instantiate_regs(nodes, orig_core.regs@, env_ext)[i]
            == spec_instantiate_regs(nodes, orig_core.regs@, env_ld)[i]
    by {
        match orig_core.regs@[i] {
            AbsByte::PubExpr { node, .. } => {
                lemma_eval_node_same_sym(nodes, node as nat, env_ext, env_ld);
            }
            _ => {}
        }
    };
    assert(spec_instantiate_regs(nodes, orig_core.regs@, env_ext) =~= spec_instantiate_regs(nodes, orig_core.regs@, env_ld));
    if let AbsFlag::Sym(n) = orig_core.flags.cf {
        lemma_eval_node_same_sym(nodes, n as nat, env_ext, env_ld);
    }
    if let AbsFlag::Sym(n) = orig_core.flags.pf {
        lemma_eval_node_same_sym(nodes, n as nat, env_ext, env_ld);
    }
    if let AbsFlag::Sym(n) = orig_core.flags.af {
        lemma_eval_node_same_sym(nodes, n as nat, env_ext, env_ld);
    }
    if let AbsFlag::Sym(n) = orig_core.flags.zf {
        lemma_eval_node_same_sym(nodes, n as nat, env_ext, env_ld);
    }
    if let AbsFlag::Sym(n) = orig_core.flags.sf {
        lemma_eval_node_same_sym(nodes, n as nat, env_ext, env_ld);
    }
    if let AbsFlag::Sym(n) = orig_core.flags.of {
        lemma_eval_node_same_sym(nodes, n as nat, env_ext, env_ld);
    }
    if let AbsFlag::Sym(n) = orig_core.flags.df {
        lemma_eval_node_same_sym(nodes, n as nat, env_ext, env_ld);
    }
    if let AbsFlag::Sym(n) = orig_core.flags.if_flag {
        lemma_eval_node_same_sym(nodes, n as nat, env_ext, env_ld);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_mixed_pub_prefix_load_post_state_matches(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    old_prs: Seq<PubMemRange>,
    env_ld: PubEnv,
    env_ext: PubEnv,
    rel_pre_ld: SpecRelState,
    rel_post: SpecRelState,
    inst: X86Inst,
    inst_len: u64,
    dr: u8,
    width: Width,
    has_rex: bool,
    ma: MemAddr,
    ea: u64,
    sw_reg: SecWord,
    ext: ExtStepInput,
    param_env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        inst == (X86Inst::Mov { width, has_rex, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(ma) }),
        dr < 16u8,
        spec_read_mem_concrete(s, ea, width).is_some(),
        ({
            let val = spec_read_mem_concrete(s, ea, width).unwrap();
            forall|k: int| 0 <= k < width.spec_bytes() ==>
                sec_byte_matches(#[trigger] sw_reg.bytes[k], param_env, spec_extract_byte(val, k))
        }),
        rel_matches(spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld), param_env, s),
        rel_post.regs == spec_write_reg_rel(rel_pre_ld.regs, dr, width, has_rex, sw_reg),
        rel_post.flags == rel_pre_ld.flags,
        rel_post.if_flag == rel_pre_ld.if_flag,
        rel_post.rip == s.rip.wrapping_add(inst_len),
        spec_eval_addr_ct(rel_pre_ld, ma, s.rip.wrapping_add(inst_len)) == Some(ea),
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.regs
            == spec_write_reg_concrete(s.regs, dr, width, has_rex, spec_read_mem_concrete(s, ea, width).unwrap()),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.flags == s.flags,
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.if_flag == s.if_flag,
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.rip == s.rip.wrapping_add(inst_len),
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.mem == s.mem,
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.mem_readable == s.mem_readable,
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.mem_writable == s.mem_writable,
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.mem_sink == s.mem_sink,
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.mem_dma == s.mem_dma,
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.irq_handler_rip == s.irq_handler_rip,
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.ymm == s.ymm,
        forall|r: int| 0 <= r < regions.len() ==> (
            spec_region_base(nodes, #[trigger] regions[r], env_ext) == spec_region_base(nodes, regions[r], env_ld)
            && spec_region_len(nodes, regions[r], env_ext) == spec_region_len(nodes, regions[r], env_ld)
        ),
        env_ext.vars == env_ld.vars,
        env_ext.pub_mem == env_ld.pub_mem,
        spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post).mem
            == spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld).mem,
        spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post).mem_readable
            == spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld).mem_readable,
        spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post).mem_writable
            == spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld).mem_writable,
        spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post).mem_sink
            == spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld).mem_sink,
        spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post).mem_dma
            == spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld).mem_dma,
        rel_post.irq_handler_rip == rel_pre_ld.irq_handler_rip,
        rel_post.ymm == None,
    ensures
        rel_matches(
            spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post),
            param_env,
            eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0,
        ),
{
    let rel_w_ld = spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld);
    let rel_w_post = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post);
    let val = spec_read_mem_concrete(s, ea, width).unwrap();
    let s_post = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0;
    assert(s.regs.len() == 128);
    assert(rel_w_ld.regs == rel_pre_ld.regs) by { reveal(spec_with_pub_ranges); };
    lemma_write_reg_rel_sound(rel_pre_ld.regs, param_env, s.regs, dr, width, has_rex, sw_reg, val);
    assert(rel_w_post.regs == rel_post.regs) by { reveal(spec_with_pub_ranges); };
    assert(rel_w_post.flags == rel_post.flags) by { reveal(spec_with_pub_ranges); };
    assert(rel_w_post.if_flag == rel_post.if_flag) by { reveal(spec_with_pub_ranges); };
    assert(rel_w_post.rip == rel_post.rip) by { reveal(spec_with_pub_ranges); };
    assert(rel_w_post.ymm == None) by { reveal(spec_with_pub_ranges); };
    assert(rel_w_post.irq_handler_rip == rel_w_ld.irq_handler_rip) by { reveal(spec_with_pub_ranges); };
    assert(rel_matches(rel_w_post, param_env, s_post));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(250)]
proof fn lemma_step_m3_mixed_pub_prefix_load_pair(
    nodes: Seq<SymNode>,
    num_vars: u16,
    regions: Seq<MemRegionSpec>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    orig_core: SymCoreState,
    post_core: SymCoreState,
    old_ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    region_invs: Seq<RegionValInv>,
    pre_cur_var: u16,
    post_cur_var: u16,
    inst: X86Inst,
    inst_len: u64,
    dr: u8,
    width: Width,
    has_rex: bool,
    ma: MemAddr,
    mc: MemAccessCert,
    r_idx: u8,
    reg: MemRegionSpec,
    c_off: u32,
    pub_w: Width,
    fv: u16,
    vn: u16,
    aw: AbsWord,
    flb: FreshLoadBind,
    env: PubEnv,
    ext: ExtStepInput,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        spec_nodes_wf(nodes, num_vars as int),
        num_vars < 65535,
        spec_regions_wf(regions, nodes.len() as int),
        spec_region_invs_basic_wf(region_invs, regions, nodes),
        spec_abs_regs_wf(orig_core.regs@, nodes.len() as int),
        spec_sym_flags_wf(orig_core.flags, nodes.len() as int),
        spec_overrides_wf(old_ovs, regions.len() as int, nodes.len() as int),
        spec_overrides_default_compat(regions, old_ovs),
        spec_pub_ranges_wf(old_prs, regions, nodes.len() as int),
        spec_state_var_bounds_ok(nodes, regions, orig_core, old_ovs, pre_cur_var),
        spec_pub_ranges_var_bounds_ok(nodes, old_prs, pre_cur_var),
        spec_node_var_bound(nodes, mc.addr_node as nat) <= pre_cur_var,
        inst == (X86Inst::Mov { width, has_rex, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(ma) }),
        dr < 16u8,
        width.spec_bytes() >= 2,
        pub_w.spec_bytes() <= 4 && pub_w.spec_bytes() <= width.spec_bytes(),
        (r_idx as int) < regions.len(),
        regions[r_idx as int] == reg,
        spec_region_uses_overrides(reg.kind),
        mc.region_idx == r_idx,
        mc.const_off == Some(c_off),
        c_off <= u32::MAX - 8,
        mc.addr_node < nodes.len(),
        (vn as int) < nodes.len(),
        nodes[vn as int] == SymNode::Var(fv),
        fv < 65535,
        fv == pre_cur_var,
        post_cur_var == (fv + 1) as u16,
        flb == (FreshLoadBind {
            var_idx: fv,
            var_node: vn,
            addr_node: mc.addr_node,
            region_idx: r_idx,
            width: pub_w,
            inv_idx: None,
        }),
        forall|k: int| 0 <= k < pub_w.spec_bytes() ==> (
            aw.bytes[k] == (AbsByte::PubExpr { node: vn, byte_idx: k as u8 })
            && spec_region_default_is_pub(reg.default_class, (c_off as int) + k)
        ),
        forall|k: int| pub_w.spec_bytes() <= k < 8 ==> aw.bytes[k] == AbsByte::Secret,
        forall|n_s: Seq<SymNode>, e_s: PubEnv|
            #[trigger] spec_instantiate_regs(n_s, post_core.regs@, e_s)
                == spec_write_reg_rel(
                    spec_instantiate_regs(n_s, orig_core.regs@, e_s),
                    dr, width, has_rex, spec_instantiate_word(n_s, aw, e_s),
                ),
        post_core.flags == orig_core.flags,
        post_core.rip == orig_core.rip.wrapping_add(inst_len),
        spec_eval_addr_ct(
            spec_instantiate_rel(
                nodes, regions, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs,
                spec_bind_fresh_load_env(nodes, regions, old_ovs, flb, env),
            ),
            ma,
            orig_core.rip.wrapping_add(inst_len),
        ) == Some(spec_eval_node(nodes, mc.addr_node as nat, spec_bind_fresh_load_env(nodes, regions, old_ovs, flb, env))),
        spec_mem_access_valid(nodes, regions, width, mc, spec_bind_fresh_load_env(nodes, regions, old_ovs, flb, env)),
        spec_steps_hold_prefix(nodes, steps, steps.len() as int, env),
        spec_steps_hold_prefix(nodes, steps, steps.len() as int, spec_bind_fresh_load_env(nodes, regions, old_ovs, flb, env)),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, spec_bind_fresh_load_env(nodes, regions, old_ovs, flb, env)),
        env.vars.len() >= (post_cur_var as nat),
        spec_fresh_load_env_ok(nodes, regions, old_ovs, Some(flb), spec_bind_fresh_load_env(nodes, regions, old_ovs, flb, env)),
        rel_matches(
            spec_with_pub_ranges(
                nodes, regions, old_prs, env,
                spec_instantiate_rel(nodes, regions, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
            ),
            param_env1, s1,
        ),
        rel_matches(
            spec_with_pub_ranges(
                nodes, regions, old_prs, env,
                spec_instantiate_rel(nodes, regions, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
            ),
            param_env2, s2,
        ),
        spec_region_invs_hold(nodes, regions, region_invs, env, s1),
        spec_region_invs_hold(nodes, regions, region_invs, env, s2),
    ensures
        ({
            let env_ext = spec_m3_post_env(
                nodes, regions, orig_core, old_ovs,
                pre_cur_var, post_cur_var, Some(flb), None,
                inst, inst_len, ext, env,
            );
            let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
            let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
            let rel_post = spec_instantiate_rel(nodes, regions, post_core.regs@, post_core.flags, post_core.rip, old_ovs, env_ext);
            let rel_w_post = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post);
            opt1.is_some()
                && opt2.is_some()
                && opt1.unwrap().1 == opt2.unwrap().1
                && opt1.unwrap().0.rip == post_core.rip
                && opt2.unwrap().0.rip == post_core.rip
                && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                && spec_region_invs_hold(nodes, regions, region_invs, env_ext, opt1.unwrap().0)
                && spec_region_invs_hold(nodes, regions, region_invs, env_ext, opt2.unwrap().0)
                && opt1.unwrap().0.mem == s1.mem
                && opt2.unwrap().0.mem == s2.mem
        }),
{
    let fallthrough = post_core.rip;
    let env_ld = spec_bind_fresh_load_env(nodes, regions, old_ovs, flb, env);
    lemma_m3_instantiate_rel_var_bound_eq(
        nodes, num_vars as int, regions, old_prs, orig_core, old_ovs, pre_cur_var, env, env_ld,
    );
    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env_ld) == spec_region_base(nodes, regions[r], env)
        && spec_region_len(nodes, regions[r], env_ld) == spec_region_len(nodes, regions[r], env)
    ) by {
        assert(spec_region_wf(regions[r], nodes.len() as int));
        lemma_eval_node_var_bound(nodes, num_vars as int, regions[r].base_node as nat, pre_cur_var as nat, env_ld, env);
        lemma_eval_node_var_bound(nodes, num_vars as int, regions[r].len_node as nat, pre_cur_var as nat, env_ld, env);
    };
    lemma_region_invs_hold_region_eq(nodes, regions, region_invs, env, env_ld, s1);
    lemma_region_invs_hold_region_eq(nodes, regions, region_invs, env, env_ld, s2);
    let rel_pre_ld = spec_instantiate_rel(nodes, regions, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env_ld);
    let rel_w_ld = spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld);
    let env_ext = lemma_sync_rw_pub_mem_noop_mov_alu(
        nodes, regions, old_ovs, old_prs,
        orig_core.regs@, orig_core.flags, orig_core.rip,
        post_core.regs@, post_core.flags, post_core.rip,
        inst, inst_len, env_ld,
    );
    let rel_post = spec_instantiate_rel(nodes, regions, post_core.regs@, post_core.flags, post_core.rip, old_ovs, env_ext);
    let rel_w_post = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post);
    lemma_region_invs_hold_region_eq(nodes, regions, region_invs, env_ld, env_ext, s1);
    lemma_region_invs_hold_region_eq(nodes, regions, region_invs, env_ld, env_ext, s2);

    assert(spec_mem_access_valid(nodes, regions, width, mc, env_ld));
    assert(regions[r_idx as int] == reg);
    let rbase = spec_region_base(nodes, reg, env_ld);
    let rlen = spec_region_len(nodes, reg, env_ld);
    let ea = spec_eval_node(nodes, mc.addr_node as nat, env_ld);
    assert(spec_eval_addr_ct(rel_pre_ld, ma, fallthrough) == Some(ea));
    lemma_eval_addr_ct_sound(rel_w_ld, param_env1, s1, ma, fallthrough, ea);
    lemma_eval_addr_ct_sound(rel_w_ld, param_env2, s2, ma, fallthrough, ea);
    assert(rel_w_ld.regs == rel_pre_ld.regs) by { reveal(spec_with_pub_ranges); };

    assert(spec_region_wf(reg, nodes.len() as int));
    let last_k = width.spec_bytes() - 1;
    assert(spec_region_contains(rbase, rlen, (ea + last_k) as u64));
    assert(((ea + last_k) as u64) as int == (ea as int) + last_k);
    assert((ea as int) + width.spec_bytes() <= (u64::MAX as int) + 1);
    lemma_mixed_pub_prefix_load_bytes(
        nodes, num_vars, regions, rdata_base, rdata, orig_core, old_ovs, old_prs,
        r_idx, reg, c_off, width, pub_w, fv, vn, aw, env_ld, env_ext, ea,
    );
    let bound_val = env_ld.vars[fv as int];
    let sw_reg = spec_instantiate_word(nodes, aw, env_ext);
    assert forall|k: int| 0 <= k < pub_w.spec_bytes() implies
        sw_reg.bytes[k] == SecByte::Public(spec_extract_byte(bound_val, k))
    by {
        assert(rel_w_ld.mem[(ea + k) as u64] == SecByte::Public(spec_extract_byte(bound_val, k)));
    };
    lemma_mixed_pub_prefix_load_state_read(rel_w_ld, param_env1, s1, ea, width, pub_w, bound_val, sw_reg);
    lemma_mixed_pub_prefix_load_state_read(rel_w_ld, param_env2, s2, ea, width, pub_w, bound_val, sw_reg);
    let val1 = spec_read_mem_concrete(s1, ea, width).unwrap();
    let val2 = spec_read_mem_concrete(s2, ea, width).unwrap();
    lemma_mixed_pub_prefix_load_env_ext_core(nodes, orig_core, post_core, env_ld, env_ext);
    assert(rel_post.regs == spec_write_reg_rel(rel_pre_ld.regs, dr, width, has_rex, sw_reg));
    assert(rel_post.flags == rel_pre_ld.flags);
    assert(rel_post.if_flag == rel_pre_ld.if_flag);
    assert(rel_post.rip == post_core.rip);
    lemma_eval_mov_load_single(inst, inst_len, ext, s1, dr, width, has_rex, ma, ea, val1);
    lemma_eval_mov_load_single(inst, inst_len, ext, s2, dr, width, has_rex, ma, ea, val2);
    let s1_post = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0;
    let s2_post = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0;
    assert(s1_post.rip == post_core.rip && s2_post.rip == post_core.rip);
    assert(eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().1
        == eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().1);
    assert(s1_post.mem == s1.mem && s2_post.mem == s2.mem);
    lemma_mixed_pub_prefix_load_post_state_matches(
        nodes, regions, old_prs, env_ld, env_ext, rel_pre_ld, rel_post,
        inst, inst_len, dr, width, has_rex, ma, ea, sw_reg, ext, param_env1, s1,
    );
    lemma_mixed_pub_prefix_load_post_state_matches(
        nodes, regions, old_prs, env_ld, env_ext, rel_pre_ld, rel_post,
        inst, inst_len, dr, width, has_rex, ma, ea, sw_reg, ext, param_env2, s2,
    );
    crate::symbolic::term::lemma_region_invs_hold_eq_mem_local(
        nodes, regions, region_invs, env_ext, s1, s1_post,
    );
    crate::symbolic::term::lemma_region_invs_hold_eq_mem_local(
        nodes, regions, region_invs, env_ext, s2, s2_post,
    );
}

/// **Rule B7a**: M3 step for `Mov reg <- mem` at a constant offset whose `[0..pub_w)` prefix bytes
/// are default-public on a non-DMA override-backed region while the remaining `[pub_w..width)` tail is
/// `Secret`. Binds `FreshLoadBind { width: pub_w, inv_idx: None, .. }` with `FreshVarDecl::Unconstrained`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub(crate) fn step_m3_mixed_pub_prefix_load_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    var_bounds: &[u16; MAX_BLOCK_NODES],
    bound_load: &mut Option<FreshLoadBind>,
    used_pub_r_idx: &mut Option<u8>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
    m3_inst: &M3InstCert<'_>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        num_vars < 65535,
        nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
        *old(bound_load) == None,
        m3_inst.pub_range_load.is_none(),
        m3_inst.pub_range_write.is_none(),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(ov_len) == *old(ov_len)
            && *final(pr_len) == *old(pr_len)
            && final(overrides)@.subrange(0, *final(ov_len) as int) == old(overrides)@.subrange(0, *old(ov_len) as int)
            && final(pub_ranges)@.subrange(0, *final(pr_len) as int) == old(pub_ranges)@.subrange(0, *old(pr_len) as int)
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (*old(cur_var) as int) <= (*final(cur_var) as int)
            && ((*final(cur_var) > *old(cur_var)) ==> (
                (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
                && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
                && spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), old(overrides)@.subrange(0, *old(ov_len) as int), *old(cur_var),
                )
                && spec_pub_ranges_var_bounds_ok(
                    nodes@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), *old(cur_var),
                )
            ))
            && *final(used_pub_r_idx) == None
            && !spec_is_ext_nonterm_inst(inst)
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), None, *final(bound_load),
            )
            && (forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    eval_inst_ext_spec(inst, inst_len, ext, s1),
                    eval_inst_ext_spec(inst, inst_len, ext, s2),
                    spec_m3_post_env(
                        nodes@, regions@, *old(core),
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env1,
                        s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env2,
                        s2,
                    )
                ]
                ({
                    let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let old_prs = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
                    let post_prs = final(pub_ranges)@.subrange(0, *final(pr_len) as int);
                    let env_ext = spec_m3_post_env(
                        nodes@, regions@, *old(core), old_ovs,
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    );
                    let env_ld = match *final(bound_load) {
                        None => env,
                        Some(flb) => spec_bind_fresh_load_env(nodes@, regions@, old_ovs, flb, env),
                    };
                    (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_ld)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_ld)
                        && ((*final(cur_var) > *old(cur_var)) ==> env.vars.len() >= (*final(cur_var) as nat))
                        && spec_fresh_load_env_ok(nodes@, regions@, old_ovs, *final(bound_load), env_ld)
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env1,
                            s1,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env2,
                            s2,
                        )
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2))
                    ==> ({
                        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                        let post_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, post_ovs, env_ext,
                        );
                        let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
                        opt1.is_some()
                            && opt2.is_some()
                            && opt1.unwrap().1 == opt2.unwrap().1
                            && opt1.unwrap().0.rip == final(core).rip
                            && opt2.unwrap().0.rip == final(core).rip
                            && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                            && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                            && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt1.unwrap().0)
                            && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt2.unwrap().0)
                            && opt1.unwrap().0.mem == s1.mem
                            && opt2.unwrap().0.mem == s2.mem
                    })
                }))
        ),
{
    let ghost orig_core = *core;
    let ghost old_ovs = overrides@.subrange(0, *ov_len as int);
    let ghost old_prs = pub_ranges@.subrange(0, *pr_len as int);
    let pre_cur_var_exec = *cur_var;
    let X86Inst::Mov { width, has_rex, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(ma) } = inst else {
        return false;
    };
    if dr >= 16 || !matches!(width, Width::W16 | Width::W32 | Width::W64) {
        return false;
    }
    let Some(mc) = hint.mem_src else {
        return false;
    };
    let Some(c_off) = mc.const_off else {
        return false;
    };
    let Some(vn) = mc.load_pub_node else {
        return false;
    };
    if c_off > u32::MAX - 8 || mc.inv_val_cert.is_some() || mc.sub_range.is_some() || mc.stride_slot.is_some() {
        return false;
    }
    let r_idx = mc.region_idx;
    if (r_idx as usize) >= regions.len() {
        return false;
    }
    let reg = regions[r_idx as usize];
    if reg.is_dma
        || !region_uses_overrides_exec(reg.kind)
        || !matches!(reg.default_class, RegionDefault::StridedPubPrefix { .. } | RegionDefault::StridedSecretRanges { .. })
    {
        return false;
    }
    let wb = width.byte_len();
    let p0 = check_region_default_is_pub(reg.default_class, c_off);
    let p1 = wb >= 2 && check_region_default_is_pub(reg.default_class, c_off + 1);
    let p2 = wb >= 4 && check_region_default_is_pub(reg.default_class, c_off + 2);
    let p3 = wb >= 4 && check_region_default_is_pub(reg.default_class, c_off + 3);
    let p4_7 = wb >= 8
        && check_region_default_is_pub(reg.default_class, c_off + 4)
        && check_region_default_is_pub(reg.default_class, c_off + 5)
        && check_region_default_is_pub(reg.default_class, c_off + 6)
        && check_region_default_is_pub(reg.default_class, c_off + 7);
    let all_pub = p0 && (wb < 2 || p1) && (wb < 4 || (p2 && p3)) && (wb < 8 || p4_7);
    if !p0 || all_pub {
        return false;
    }
    let pub_w: Width = if matches!(width, Width::W64) && p0 && p1 && p2 && p3 {
        Width::W32
    } else if matches!(width, Width::W32 | Width::W64) && p0 && p1 {
        Width::W16
    } else {
        Width::W8
    };
    let pub_wb = pub_w.byte_len();

    let fv = *cur_var;
    if fv < bctx.num_entry_vars || fv >= num_vars || fv == 65535 {
        return false;
    }
    let fi = (fv - bctx.num_entry_vars) as usize;
    if fi >= bctx.fresh_vars.len() {
        return false;
    }
    if !matches!(bctx.fresh_vars[fi], FreshVarDecl::Unconstrained) {
        return false;
    }
    if (vn as usize) >= nodes.len() || !sym_node_eq(nodes[vn as usize], SymNode::Var(fv)) {
        return false;
    }

    if !check_state_var_bounds_exec(nodes, regions, core, overrides, *ov_len, var_bounds, pre_cur_var_exec) {
        return false;
    }
    proof {
        assert forall|k: int| 0 <= k < (*pr_len as int) implies
            (#[trigger] pub_ranges@[k]).off_node < nodes@.len()
            && pub_ranges@[k].len_node < nodes@.len()
        by {
            assert(pub_ranges@.subrange(0, *pr_len as int)[k] == pub_ranges@[k]);
        };
    }
    if !check_pub_ranges_var_bounds_exec(pub_ranges, *pr_len, var_bounds, pre_cur_var_exec, Ghost(nodes@)) {
        return false;
    }

    let fallthrough = core.rip.wrapping_add(inst_len);
    if !check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, ma, fallthrough, &mc) {
        return false;
    }
    if var_bounds[mc.addr_node as usize] > pre_cur_var_exec {
        return false;
    }
    if !check_mem_access_in_bounds(nodes, num_vars, regions, rdata_base, rdata, steps, width, &mc) {
        return false;
    }

    let flb = FreshLoadBind {
        var_idx: fv,
        var_node: vn,
        addr_node: mc.addr_node,
        region_idx: r_idx,
        width: pub_w,
        inv_idx: None,
    };
    *bound_load = Some(flb);
    *cur_var = fv + 1;
    *used_pub_r_idx = None;
    let aw = AbsWord {
        bytes: [
            AbsByte::PubExpr { node: vn, byte_idx: 0 },
            if pub_wb >= 2 { AbsByte::PubExpr { node: vn, byte_idx: 1 } } else { AbsByte::Secret },
            if pub_wb >= 4 { AbsByte::PubExpr { node: vn, byte_idx: 2 } } else { AbsByte::Secret },
            if pub_wb >= 4 { AbsByte::PubExpr { node: vn, byte_idx: 3 } } else { AbsByte::Secret },
            AbsByte::Secret,
            AbsByte::Secret,
            AbsByte::Secret,
            AbsByte::Secret,
        ],
    };
    write_reg_abs_exec(&mut core.regs, dr, width, has_rex, aw, Ghost(nodes@.len() as int));
    core.rip = fallthrough;

    proof {
        assert(spec_region_wf(reg, nodes@.len() as int));
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
            implies ({
                let rbase = spec_region_base(nodes@, reg, env);
                let rlen = spec_region_len(nodes@, reg, env);
                let ea = #[trigger] spec_eval_node(nodes@, flb.addr_node as nat, env);
                (ea as int) + flb.width.spec_bytes() <= (u64::MAX as int) + 1
                    && (forall|k: int| 0 <= k < flb.width.spec_bytes() ==> (
                        spec_region_contains(rbase, rlen, #[trigger] ((ea + k) as u64))
                        && ({
                            let sb = spec_scan_region_byte(nodes@, regions@, old_ovs, env, (ea + k) as u64, 0);
                            sb == SecByte::Public(spec_pub_byte_or_zero(sb))
                        })
                    ))
                    && true
            })
        by {
            lemma_step_m3_mixed_pub_prefix_load_bind_ok(
                nodes@, regions@, rdata_base, rdata@, steps@, old_ovs,
                reg, r_idx, width, pub_w, c_off, mc, flb, env,
            );
        };

        assert forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            #![trigger
                eval_inst_ext_spec(inst, inst_len, ext, s1),
                eval_inst_ext_spec(inst, inst_len, ext, s2),
                spec_m3_post_env(
                    nodes@, regions@, orig_core, old_ovs,
                    pre_cur_var_exec, *cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
                    ),
                    param_env1, s1,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
                    ),
                    param_env2, s2,
                )
            ]
            ({
                let env_ld = spec_bind_fresh_load_env(nodes@, regions@, old_ovs, flb, env);
                let rel_w_pre = spec_with_pub_ranges(
                    nodes@, regions@, old_prs, env,
                    spec_instantiate_rel(nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env),
                );
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_ld)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_ld)
                    && env.vars.len() >= (*cur_var as nat)
                    && spec_fresh_load_env_ok(nodes@, regions@, old_ovs, *bound_load, env_ld)
                    && rel_matches(rel_w_pre, param_env1, s1)
                    && rel_matches(rel_w_pre, param_env2, s2)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2)
            })
            implies ({
                let env_ext = spec_m3_post_env(
                    nodes@, regions@, orig_core, old_ovs,
                    pre_cur_var_exec, *cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                );
                let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                let rel_post = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, old_ovs, env_ext);
                let rel_w_post = spec_with_pub_ranges(nodes@, regions@, old_prs, env_ext, rel_post);
                opt1.is_some()
                    && opt2.is_some()
                    && opt1.unwrap().1 == opt2.unwrap().1
                    && opt1.unwrap().0.rip == core.rip
                    && opt2.unwrap().0.rip == core.rip
                    && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                    && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt1.unwrap().0)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt2.unwrap().0)
                    && opt1.unwrap().0.mem == s1.mem
                    && opt2.unwrap().0.mem == s2.mem
            })
        by {
            let env_ld = spec_bind_fresh_load_env(nodes@, regions@, old_ovs, flb, env);
            let rel_pre_ld = spec_instantiate_rel(
                nodes@, regions@, orig_core.regs@, orig_core.flags, orig_core.rip, old_ovs, env_ld,
            );
            assert(spec_eval_addr_ct(rel_pre_ld, ma, fallthrough) == Some(spec_eval_node(nodes@, mc.addr_node as nat, env_ld)));
            assert(spec_mem_access_valid(nodes@, regions@, width, mc, env_ld));
            lemma_step_m3_mixed_pub_prefix_load_pair(
                nodes@, num_vars, regions@, steps@, rdata_base, rdata@,
                orig_core, *core, old_ovs, old_prs, bctx.region_invs@,
                pre_cur_var_exec, *cur_var,
                inst, inst_len, dr, width, has_rex, ma, mc, r_idx, reg, c_off, pub_w,
                fv, vn, aw, flb,
                env, ext, param_env1, param_env2, s1, s2,
            );
        };
    }
    true
}

} // verus!
