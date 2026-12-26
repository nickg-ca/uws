//! Constant-time shift-compaction JSON string field extractor.

use vstd::prelude::*;

use crate::ct::{
    ct_and1, ct_eq_u8, ct_eq_u16, ct_eq_usize, ct_lt_usize, ct_not1, ct_or1, ct_select_u8,
    ct_select_u16, ct_select_usize,
};

verus! {

// ===========================================================================
// 2. Minimal JSON Field Extractor & PEM Certificate Chain Parser
// ===========================================================================

pub const JSON_CT_EMPTY_SHIFT: u16 = 0xffffu16;

pub ghost struct SpecJsonState {
    pub mode: nat,
    pub k_pos: nat,
    pub vlen: nat,
    pub overflow: bool,
    pub found: bool,
    pub out_bytes: Seq<u8>,
}

pub open spec fn spec_is_json_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8
}

pub open spec fn spec_json_step(st: SpecJsonState, b: u8, key: Seq<u8>, out_cap: nat) -> SpecJsonState {
    if st.mode == 6 {
        st
    } else if st.mode == 0 {
        if b == 0x22u8 {
            SpecJsonState { mode: 1, k_pos: 0, ..st }
        } else {
            st
        }
    } else if st.mode == 1 {
        if st.k_pos < key.len() {
            if b == key[st.k_pos as int] {
                SpecJsonState { k_pos: st.k_pos + 1, ..st }
            } else if b == 0x22u8 {
                SpecJsonState { mode: 0, k_pos: 0, ..st }
            } else if b == 0x5cu8 {
                SpecJsonState { mode: 8, k_pos: 0, ..st }
            } else {
                SpecJsonState { mode: 7, k_pos: 0, ..st }
            }
        } else {
            if b == 0x22u8 {
                SpecJsonState { mode: 2, k_pos: 0, ..st }
            } else if b == 0x5cu8 {
                SpecJsonState { mode: 8, k_pos: 0, ..st }
            } else {
                SpecJsonState { mode: 7, k_pos: 0, ..st }
            }
        }
    } else if st.mode == 2 {
        if spec_is_json_ws(b) {
            st
        } else if b == 0x3au8 {
            SpecJsonState { mode: 3, ..st }
        } else if b == 0x22u8 {
            SpecJsonState { mode: 1, k_pos: 0, ..st }
        } else {
            SpecJsonState { mode: 0, k_pos: 0, ..st }
        }
    } else if st.mode == 3 {
        if spec_is_json_ws(b) {
            st
        } else if b == 0x22u8 {
            SpecJsonState { mode: 4, vlen: 0, out_bytes: Seq::empty(), ..st }
        } else {
            SpecJsonState { mode: 0, k_pos: 0, ..st }
        }
    } else if st.mode == 4 {
        if b == 0x22u8 {
            SpecJsonState { mode: 6, found: !st.overflow, ..st }
        } else if b == 0x5cu8 {
            SpecJsonState { mode: 5, ..st }
        } else if st.vlen < out_cap {
            SpecJsonState { vlen: st.vlen + 1, out_bytes: st.out_bytes.push(b), ..st }
        } else {
            SpecJsonState { mode: 6, overflow: true, found: false, ..st }
        }
    } else if st.mode == 5 {
        // mode == 5 (VAL_ESC)
        let ch: u8 = if b == 0x6eu8 {
            0x0au8
        } else if b == 0x72u8 {
            0x0du8
        } else if b == 0x74u8 {
            0x09u8
        } else if b == 0x62u8 {
            0x08u8
        } else if b == 0x66u8 {
            0x0cu8
        } else {
            b
        };
        if st.vlen < out_cap {
            SpecJsonState { mode: 4, vlen: st.vlen + 1, out_bytes: st.out_bytes.push(ch), ..st }
        } else {
            SpecJsonState { mode: 6, overflow: true, found: false, ..st }
        }
    } else if st.mode == 7 {
        // mode == 7 (SKIP_STR)
        if b == 0x22u8 {
            SpecJsonState { mode: 0, ..st }
        } else if b == 0x5cu8 {
            SpecJsonState { mode: 8, ..st }
        } else {
            st
        }
    } else {
        // mode == 8 (SKIP_STR_ESC)
        SpecJsonState { mode: 7, ..st }
    }
}

pub open spec fn spec_json_run(json: Seq<u8>, key: Seq<u8>, out_cap: nat) -> SpecJsonState
    decreases json.len(),
{
    if json.len() == 0 {
        SpecJsonState {
            mode: 0,
            k_pos: 0,
            vlen: 0,
            overflow: false,
            found: false,
            out_bytes: Seq::empty(),
        }
    } else {
        let prev = spec_json_run(json.subrange(0, (json.len() - 1) as int), key, out_cap);
        spec_json_step(prev, json[(json.len() - 1) as int], key, out_cap)
    }
}

pub open spec fn spec_json_extract_string_field(
    json: Seq<u8>,
    key: Seq<u8>,
    out_cap: nat,
) -> Option<Seq<u8>> {
    let st = spec_json_run(json, key, out_cap);
    if st.found {
        Some(st.out_bytes)
    } else {
        None
    }
}

proof fn lemma_strict_inc_diff_mono(s: Seq<int>, a: int, b: int)
    requires
        0 <= a <= b < s.len(),
        forall|k: int| 0 <= k < s.len() - 1 ==> (#[trigger] s[k]) < s[k + 1],
    ensures
        s[a] - a <= s[b] - b,
    decreases b - a,
{
    if a < b {
        lemma_strict_inc_diff_mono(s, a, b - 1);
        assert(s[b - 1] < s[b]);
    }
}

proof fn lemma_compaction_slots_ordered(
    orig_pos: Seq<int>,
    step: int,
    j1: int,
    j2: int,
)
    requires
        step >= 1,
        forall|k: int| 0 <= k < orig_pos.len() - 1 ==> (#[trigger] orig_pos[k]) < orig_pos[k + 1],
        forall|k: int| 0 <= k < orig_pos.len() ==> k <= (#[trigger] orig_pos[k]),
        0 <= j1 < orig_pos.len(),
        0 <= j2 < orig_pos.len(),
    ensures
        ({
            let d1 = orig_pos[j1] - j1;
            let d2 = orig_pos[j2] - j2;
            let p1_pre = j1 + (d1 - (d1 % step));
            let p2_pre = j2 + (d2 - (d2 % step));
            let p1_post = j1 + (d1 - (d1 % (2 * step)));
            let p2_post = j2 + (d2 - (d2 % (2 * step)));
            (j1 < j2 ==> p1_pre < p2_pre && p1_post < p2_post)
            && (j1 < j2 && (((d2 / step) % 2) == 1)
                ==> (p1_pre == p2_pre - step ==> ((d1 / step) % 2) == 1))
        }),
{
    let d1 = orig_pos[j1] - j1;
    let d2 = orig_pos[j2] - j2;
    if j1 < j2 {
        lemma_strict_inc_diff_mono(orig_pos, j1, j2);
        assert(0 <= d1 <= d2);
        let q1 = d1 / step;
        let q2 = d2 / step;
        assert(q1 <= q2) by (nonlinear_arith)
            requires step >= 1, 0 <= d1 <= d2, q1 == d1 / step, q2 == d2 / step;
        assert(q1 * step <= q2 * step) by (nonlinear_arith)
            requires q1 <= q2, step >= 1;
        let r1 = d1 / (2 * step);
        let r2 = d2 / (2 * step);
        assert(r1 <= r2) by (nonlinear_arith)
            requires step >= 1, 0 <= d1 <= d2, r1 == d1 / (2 * step), r2 == d2 / (2 * step);
        assert(r1 * (2 * step) <= r2 * (2 * step)) by (nonlinear_arith)
            requires r1 <= r2, step >= 1;
        assert(d1 - (d1 % step) == q1 * step) by (nonlinear_arith)
            requires step >= 1, d1 >= 0, q1 == d1 / step;
        assert(d2 - (d2 % step) == q2 * step) by (nonlinear_arith)
            requires step >= 1, d2 >= 0, q2 == d2 / step;
        assert(d1 - (d1 % (2 * step)) == r1 * (2 * step)) by (nonlinear_arith)
            requires step >= 1, d1 >= 0, r1 == d1 / (2 * step);
        assert(d2 - (d2 % (2 * step)) == r2 * (2 * step)) by (nonlinear_arith)
            requires step >= 1, d2 >= 0, r2 == d2 / (2 * step);
        let p1_pre = j1 + (d1 - (d1 % step));
        let p2_pre = j2 + (d2 - (d2 % step));
        assert(p1_pre == j1 + q1 * step && p2_pre == j2 + q2 * step);
        if p1_pre == p2_pre - step {
            assert((j2 - j1) + (q2 - q1) * step == step) by (nonlinear_arith)
                requires p1_pre == p2_pre - step,
                    p1_pre == j1 + q1 * step,
                    p2_pre == j2 + q2 * step;
            assert(q2 == q1) by (nonlinear_arith)
                requires j2 - j1 >= 1, q2 >= q1, (j2 - j1) + (q2 - q1) * step == step, step >= 1;
            assert((d1 / step) == (d2 / step));
            assert(((d1 / step) % 2) == 1 <==> ((d2 / step) % 2) == 1);
        }
    }
}

pub open spec fn spec_pow2(k: nat) -> int
    decreases k,
{
    if k == 0 {
        1
    } else {
        2 * spec_pow2((k - 1) as nat)
    }
}

proof fn lemma_pow2_bounds(k: nat)
    requires
        k <= 14,
    ensures
        1 <= spec_pow2(k) <= 16384,
        k <= 13 ==> spec_pow2(k) <= 8192,
        k == 14 ==> spec_pow2(k) == 16384,
{
    assert(
        spec_pow2(0) == 1
        && spec_pow2(1) == 2
        && spec_pow2(2) == 4
        && spec_pow2(3) == 8
        && spec_pow2(4) == 16
        && spec_pow2(5) == 32
        && spec_pow2(6) == 64
        && spec_pow2(7) == 128
        && spec_pow2(8) == 256
        && spec_pow2(9) == 512
        && spec_pow2(10) == 1024
        && spec_pow2(11) == 2048
        && spec_pow2(12) == 4096
        && spec_pow2(13) == 8192
        && spec_pow2(14) == 16384
    ) by (compute_only);
}

proof fn lemma_pow2_eq_shift(k: u8, s: usize)
    requires
        k <= 14,
        s == spec_pow2(k as nat),
    ensures
        (s as u16) == (1u16 << (k as u16)),
        s <= 16384,
        s >= 1,
    decreases k,
{
    lemma_pow2_bounds(k as nat);
    if k == 0 {
        assert((1u16 << 0u16) == 1u16) by (bit_vector);
    } else {
        let pm = spec_pow2((k - 1) as nat);
        lemma_pow2_bounds((k - 1) as nat);
        lemma_pow2_eq_shift((k - 1) as u8, pm as usize);
        let k16: u16 = (k - 1) as u16;
        let sh_prev: u16 = 1u16 << k16;
        let sh_cur: u16 = 1u16 << (k as u16);
        assert(sh_cur == ((sh_prev * 2u16) as u16)) by (bit_vector)
            requires
                k <= 14u8,
                k >= 1u8,
                k16 == (k - 1) as u16,
                sh_prev == (1u16 << k16),
                sh_cur == (1u16 << (k as u16));
    }
}

proof fn lemma_div2_step(d: int, m: int)
    requires
        0 <= d < 16384,
        m >= 1,
    ensures
        ((d / m) / 2) * (2 * m) == d - (d % (2 * m)),
{
    assert((d / m) / 2 == d / (2 * m)) by (nonlinear_arith)
        requires d >= 0, m >= 1;
    assert(d - (d % (2 * m)) == (d / (2 * m)) * (2 * m)) by (nonlinear_arith)
        requires d >= 0, m >= 1;
}

proof fn lemma_compaction_step_arith(
    d: int,
    j: int,
    m: int,
    log2_step: u8,
    step_u16: u16,
    not_step_u16: u16,
)
    requires
        0 <= d < 16384,
        1 <= m <= 16384,
        log2_step < 14,
        step_u16 == m as u16,
        step_u16 == (1u16 << (log2_step as u16)),
        not_step_u16 == (0xffffu16 - step_u16) as u16,
    ensures
        ({
            let q = d / m;
            let p1 = j + (d - (d % m));
            let p2 = j + (d - (d % (2 * m)));
            let s1_val = (d - (d % m)) as u16;
            let sh_bit = (((s1_val >> (log2_step as u16)) & 1u16) as u8);
            let masked = s1_val & not_step_u16;
            &&& s1_val == ((q as u16) * step_u16) as u16
            &&& (sh_bit == 1u8 <==> (q % 2) == 1)
            &&& masked == ((d - (d % (2 * m))) as u16)
            &&& ((q % 2) == 1 <==> p1 != p2)
            &&& (p1 != p2 ==> p2 == p1 - m)
            &&& (p1 == p2 ==> ((sh_bit == 0u8) && (masked == s1_val)))
        }),
{
    assert((d - (d % m)) == (d / m) * m) by (nonlinear_arith) requires m >= 1, d >= 0;
    assert((d - (d % (2 * m))) == (d / (2 * m)) * (2 * m)) by (nonlinear_arith) requires m >= 1, d >= 0;
    let q_int = d / m;
    assert(0 <= q_int < 16384) by (nonlinear_arith) requires 0 <= d < 16384, m >= 1, q_int == d / m;
    let q: u16 = q_int as u16;
    let s1_int: int = d - (d % m);
    assert(0 <= s1_int <= d && s1_int < 16384) by (nonlinear_arith) requires 0 <= d < 16384, m >= 1, s1_int == d - (d % m);
    let s1_val: u16 = s1_int as u16;
    assert((q as u32) * (step_u16 as u32) < 16384u32 && s1_val == ((q * step_u16) as u16)) by (nonlinear_arith)
        requires 0 <= d < 16384, 1 <= m <= 16384, q == (d / m) as u16, step_u16 == m as u16,
            (d - (d % m)) == (d / m) * m, s1_val == ((d - (d % m)) as u16);
    let log16: u16 = log2_step as u16;
    let sh_u16: u16 = (s1_val >> log16) & 1u16;
    let masked: u16 = s1_val & not_step_u16;
    let q_even: u16 = q & 0xfffeu16;
    assert(
        sh_u16 <= 1u16
        && (sh_u16 == 1u16 <==> (q % 2u16) == 1u16)
        && masked == ((q_even * step_u16) as u16)
        && q_even == (((q / 2u16) * 2u16) as u16)
        && ((q as u32) / 2u32) * 2u32 * (step_u16 as u32) < 16384u32
        && (((q_even as u32) * (step_u16 as u32)) as u16) == ((q_even * step_u16) as u16)
    ) by (bit_vector)
        requires
            log16 < 14u16,
            step_u16 == (1u16 << log16),
            not_step_u16 == (0xffffu16 - step_u16) as u16,
            (q as u32) * (step_u16 as u32) < 16384u32,
            s1_val == ((q * step_u16) as u16),
            sh_u16 == ((s1_val >> log16) & 1u16),
            masked == (s1_val & not_step_u16),
            q_even == (q & 0xfffeu16);
    lemma_div2_step(d, m);
    assert((q_even * step_u16) as int == ((d / m) / 2) * (2 * m)) by (nonlinear_arith)
        requires
            0 <= d < 16384,
            1 <= m <= 16384,
            q == (d / m) as u16,
            step_u16 == m as u16,
            q_even == (((q / 2u16) * 2u16) as u16),
            ((q as u32) / 2u32) * 2u32 * (step_u16 as u32) < 16384u32,
            (((q_even as u32) * (step_u16 as u32)) as u16) == ((q_even * step_u16) as u16);
    assert(masked == ((d - (d % (2 * m))) as u16));
    let sh_bit: u8 = sh_u16 as u8;
    let qh = q_int / 2;
    let qr = q_int % 2;
    assert(q_int == 2 * qh + qr && (qr == 0 || qr == 1));
    assert((2 * qh + qr) * m == qh * (2 * m) + qr * m) by (nonlinear_arith);
    assert(qr == 0 ==> qr * m == 0);
    assert(qr == 1 ==> qr * m == m) by (nonlinear_arith);
    let p1 = j + (d - (d % m));
    let p2 = j + (d - (d % (2 * m)));
    assert(p1 == p2 + qr * m);
    assert(((q % 2u16) == 1u16) <==> (qr == 1)) by (nonlinear_arith)
        requires 0 <= q_int < 16384, q == q_int as u16, qr == q_int % 2;
    assert((qr == 1) <==> p1 != p2) by (nonlinear_arith)
        requires p1 == p2 + qr * m, m >= 1, qr == 0 || qr == 1;
    assert(p1 != p2 ==> p2 == p1 - m) by (nonlinear_arith)
        requires p1 == p2 + qr * m, m >= 1, qr == 0 || qr == 1;
    assert(p1 == p2 ==> sh_bit == 0u8 && masked == s1_val);
}

pub open spec fn spec_compaction_slot(orig_pos: Seq<int>, m: int, cut: int, j: int) -> int {
    let d = orig_pos[j] - j;
    let p1 = j + (d - (d % m));
    let p2 = j + (d - (d % (2 * m)));
    if p1 != p2 && p2 < cut { p2 } else { p1 }
}

#[verifier::opaque]
spec fn spec_strict_inc(s: Seq<int>) -> bool {
    forall|a: int| 0 <= a < s.len() - 1 ==> (#[trigger] s[a]) < s[a + 1]
}

#[verifier::opaque]
spec fn spec_orig_bounds(s: Seq<int>, n: int) -> bool {
    forall|a: int| 0 <= a < s.len() ==> a <= (#[trigger] s[a]) && s[a] < n
}

proof fn lemma_compaction_slots_ordered_opaque(
    orig_pos: Seq<int>,
    step: int,
    j1: int,
    j2: int,
    n: int,
)
    requires
        step >= 1,
        spec_strict_inc(orig_pos),
        spec_orig_bounds(orig_pos, n),
        0 <= j1 < orig_pos.len(),
        0 <= j2 < orig_pos.len(),
    ensures
        ({
            let d1 = orig_pos[j1] - j1;
            let d2 = orig_pos[j2] - j2;
            let p1_pre = j1 + (d1 - (d1 % step));
            let p2_pre = j2 + (d2 - (d2 % step));
            let p1_post = j1 + (d1 - (d1 % (2 * step)));
            let p2_post = j2 + (d2 - (d2 % (2 * step)));
            (j1 < j2 ==> p1_pre < p2_pre && p1_post < p2_post)
            && (j1 < j2 && (((d2 / step) % 2) == 1)
                ==> (p1_pre == p2_pre - step ==> ((d1 / step) % 2) == 1))
        }),
{
    reveal(spec_strict_inc);
    reveal(spec_orig_bounds);
    lemma_compaction_slots_ordered(orig_pos, step, j1, j2);
}

#[verifier::opaque]
spec fn spec_slot_placed(
    orig_pos: Seq<int>,
    expected_bytes: Seq<u8>,
    pre_shift: Seq<u16>,
    pre_work: Seq<u8>,
    n: int,
    m: int,
    k: int,
) -> bool {
    forall|j: int| 0 <= j < orig_pos.len() ==> {
        let d = (#[trigger] orig_pos[j]) - j;
        let p1 = j + (d - (d % m));
        let p2 = j + (d - (d % (2 * m)));
        let s = if p1 != p2 && p2 < k { p2 } else { p1 };
        let target = if p1 != p2 && p2 < k { d - (d % (2 * m)) } else { d - (d % m) };
        &&& 0 <= s < n
        &&& (pre_shift[s] as int) == target
        &&& pre_work[s] == expected_bytes[j]
    }
}

proof fn lemma_slot_placed_at(
    orig_pos: Seq<int>,
    expected_bytes: Seq<u8>,
    pre_shift: Seq<u16>,
    pre_work: Seq<u8>,
    n: int,
    m: int,
    k: int,
    j: int,
)
    requires
        spec_slot_placed(orig_pos, expected_bytes, pre_shift, pre_work, n, m, k),
        0 <= j < orig_pos.len(),
    ensures
        ({
            let d = orig_pos[j] - j;
            let p1 = j + (d - (d % m));
            let p2 = j + (d - (d % (2 * m)));
            let s = if p1 != p2 && p2 < k { p2 } else { p1 };
            let target = if p1 != p2 && p2 < k { d - (d % (2 * m)) } else { d - (d % m) };
            &&& 0 <= s < n
            &&& (pre_shift[s] as int) == target
            &&& pre_work[s] == expected_bytes[j]
        }),
{
    reveal(spec_slot_placed);
}

proof fn lemma_orig_bounds_at(s: Seq<int>, n: int, a: int)
    requires
        spec_orig_bounds(s, n),
        0 <= a < s.len(),
    ensures
        a <= s[a] && s[a] < n,
{
    reveal(spec_orig_bounds);
}

proof fn lemma_compaction_source_at_km(
    orig_pos: Seq<int>,
    expected_bytes: Seq<u8>,
    pre_shift: Seq<u16>,
    pre_work: Seq<u8>,
    n: int,
    k: int,
    m: int,
    log2_step: u8,
    step_u16: u16,
    not_step_u16: u16,
    r_sh: u16,
    r_val: u8,
    not_empty: u8,
    bit_m: u8,
    has_bit: u8,
    next_r_sh: u16,
) -> (j_src: int)
    requires
        1 <= m < n <= 16384,
        0 <= k < n - m,
        log2_step < 14,
        step_u16 == m as u16,
        step_u16 == (1u16 << (log2_step as u16)),
        not_step_u16 == (0xffffu16 - step_u16) as u16,
        pre_shift.len() >= n && pre_work.len() >= n,
        expected_bytes.len() == orig_pos.len(),
        r_sh == pre_shift[k + m],
        r_val == pre_work[k + m],
        not_empty == if r_sh != JSON_CT_EMPTY_SHIFT { 1u8 } else { 0u8 },
        bit_m == (((r_sh >> (log2_step as u16)) & 1u16) as u8),
        has_bit == if bit_m == 1u8 && not_empty == 1u8 { 1u8 } else { 0u8 },
        next_r_sh == (r_sh & not_step_u16),
        spec_strict_inc(orig_pos),
        spec_orig_bounds(orig_pos, n),
        spec_slot_placed(orig_pos, expected_bytes, pre_shift, pre_work, n, m, k),
        (exists|j: int| 0 <= j < orig_pos.len() && k + m == (#[trigger] spec_compaction_slot(orig_pos, m, k, j)))
            || pre_shift[k + m] == JSON_CT_EMPTY_SHIFT,
    ensures
        has_bit == 1u8 ==> {
            &&& 0 <= j_src < orig_pos.len()
            &&& spec_compaction_slot(orig_pos, m, k, j_src) == k + m
            &&& spec_compaction_slot(orig_pos, m, k + 1, j_src) == k
            &&& ({
                let d_src = orig_pos[j_src] - j_src;
                &&& (next_r_sh as int) == d_src - (d_src % (2 * m))
                &&& r_val == expected_bytes[j_src]
            })
            &&& forall|j: int| 0 <= j < orig_pos.len() && j != j_src ==> ({
                let s = #[trigger] spec_compaction_slot(orig_pos, m, k, j);
                &&& (#[trigger] spec_compaction_slot(orig_pos, m, k + 1, j)) == s
                &&& s != k
                &&& s != k + m
            })
        },
        has_bit == 0u8 ==> forall|j: int| 0 <= j < orig_pos.len() ==> ({
            (#[trigger] spec_compaction_slot(orig_pos, m, k + 1, j)) == (#[trigger] spec_compaction_slot(orig_pos, m, k, j))
        }),
{
    if r_sh == JSON_CT_EMPTY_SHIFT {
        assert(not_empty == 0u8);
        assert(has_bit == 0u8);
        assert forall|j: int| 0 <= j < orig_pos.len() implies ({
            (#[trigger] spec_compaction_slot(orig_pos, m, k + 1, j)) == (#[trigger] spec_compaction_slot(orig_pos, m, k, j))
        }) by {
            lemma_orig_bounds_at(orig_pos, n, j);
            lemma_slot_placed_at(orig_pos, expected_bytes, pre_shift, pre_work, n, m, k, j);
            let d = orig_pos[j] - j;
            assert(0 <= d < 16384);
            lemma_compaction_step_arith(d, j, m, log2_step, step_u16, not_step_u16);
            let p1 = j + (d - (d % m));
            let p2 = j + (d - (d % (2 * m)));
            if p1 != p2 && p2 == k {
                assert(p1 == k + m);
                assert(spec_compaction_slot(orig_pos, m, k, j) == p1);
                assert((pre_shift[k + m] as int) == d - (d % m));
                assert(false);
            }
        }
        return 0;
    }
    let j_src = choose|a: int| 0 <= a < orig_pos.len() && k + m == (#[trigger] spec_compaction_slot(orig_pos, m, k, a));
    lemma_orig_bounds_at(orig_pos, n, j_src);
    lemma_slot_placed_at(orig_pos, expected_bytes, pre_shift, pre_work, n, m, k, j_src);
    let d_src = orig_pos[j_src] - j_src;
    assert(0 <= d_src < 16384);
    lemma_compaction_step_arith(d_src, j_src, m, log2_step, step_u16, not_step_u16);
    let p1_src = j_src + (d_src - (d_src % m));
    let p2_src = j_src + (d_src - (d_src % (2 * m)));
    if p1_src != p2_src && p2_src < k {
        assert(p2_src == k + m);
        assert(false);
    }
    assert(p1_src == k + m);
    assert((r_sh as int) == d_src - (d_src % m));
    assert(r_sh == ((d_src - (d_src % m)) as u16));
    assert(r_val == expected_bytes[j_src]);
    if has_bit == 1u8 {
        assert(bit_m == 1u8);
        assert(p1_src != p2_src);
        assert(p2_src == k);
        assert(next_r_sh == ((d_src - (d_src % (2 * m))) as u16));
        assert(0 <= d_src - (d_src % (2 * m)) < 16384) by (nonlinear_arith)
            requires 0 <= d_src < 16384, m >= 1;
        assert((next_r_sh as int) == d_src - (d_src % (2 * m)));
        assert forall|j: int| 0 <= j < orig_pos.len() && j != j_src implies ({
            let s = #[trigger] spec_compaction_slot(orig_pos, m, k, j);
            &&& (#[trigger] spec_compaction_slot(orig_pos, m, k + 1, j)) == s
            &&& s != k
            &&& s != k + m
        }) by {
            lemma_orig_bounds_at(orig_pos, n, j);
            let d = orig_pos[j] - j;
            assert(0 <= d < 16384);
            lemma_compaction_step_arith(d, j, m, log2_step, step_u16, not_step_u16);
            let p1 = j + (d - (d % m));
            let p2 = j + (d - (d % (2 * m)));
            if j < j_src {
                lemma_compaction_slots_ordered_opaque(orig_pos, m, j, j_src, n);
                assert(p1 < k + m);
                assert(p2 < k);
                if p1 == k {
                    if p1 != p2 {
                        assert(p2 == k - m);
                    } else {
                        assert(p1 == p1_src - m);
                        assert(((d / m) % 2) == 1);
                        assert(false);
                    }
                }
            } else {
                lemma_compaction_slots_ordered_opaque(orig_pos, m, j_src, j, n);
                assert(p1 > k + m);
                assert(p2 > k);
            }
        }
    } else {
        assert(bit_m == 0u8);
        assert(p1_src == p2_src);
        assert forall|j: int| 0 <= j < orig_pos.len() implies ({
            (#[trigger] spec_compaction_slot(orig_pos, m, k + 1, j)) == (#[trigger] spec_compaction_slot(orig_pos, m, k, j))
        }) by {
            lemma_orig_bounds_at(orig_pos, n, j);
            let d = orig_pos[j] - j;
            assert(0 <= d < 16384);
            lemma_compaction_step_arith(d, j, m, log2_step, step_u16, not_step_u16);
            let p1 = j + (d - (d % m));
            let p2 = j + (d - (d % (2 * m)));
            if p1 != p2 && p2 == k {
                assert(p1 == k + m);
                if j < j_src {
                    lemma_compaction_slots_ordered_opaque(orig_pos, m, j, j_src, n);
                    assert(false);
                } else if j > j_src {
                    lemma_compaction_slots_ordered_opaque(orig_pos, m, j_src, j, n);
                    assert(false);
                } else {
                    assert(false);
                }
            }
        }
    }
    j_src
}

proof fn lemma_compaction_iter_step(
    orig_pos: Seq<int>,
    expected_bytes: Seq<u8>,
    pre_shift: Seq<u16>,
    post_shift: Seq<u16>,
    pre_work: Seq<u8>,
    post_work: Seq<u8>,
    n: int,
    k: int,
    m: int,
    log2_step: u8,
    step_u16: u16,
    not_step_u16: u16,
    r_sh: u16,
    r_val: u8,
    not_empty: u8,
    bit_m: u8,
    has_bit: u8,
    next_r_sh: u16,
)
    requires
        1 <= m < n <= 16384,
        0 <= k < n - m,
        log2_step < 14,
        step_u16 == m as u16,
        step_u16 == (1u16 << (log2_step as u16)),
        not_step_u16 == (0xffffu16 - step_u16) as u16,
        pre_shift.len() >= n && post_shift.len() == pre_shift.len(),
        pre_work.len() >= n && post_work.len() == pre_work.len(),
        expected_bytes.len() == orig_pos.len(),
        r_sh == pre_shift[k + m],
        r_val == pre_work[k + m],
        not_empty == if r_sh != JSON_CT_EMPTY_SHIFT { 1u8 } else { 0u8 },
        bit_m == (((r_sh >> (log2_step as u16)) & 1u16) as u8),
        has_bit == if bit_m == 1u8 && not_empty == 1u8 { 1u8 } else { 0u8 },
        next_r_sh == (r_sh & not_step_u16),
        post_shift[k] == if has_bit == 1u8 { next_r_sh } else { pre_shift[k] },
        post_shift[k + m] == if has_bit == 1u8 { JSON_CT_EMPTY_SHIFT } else { r_sh },
        forall|p: int| 0 <= p < n && p != k && p != k + m ==> (#[trigger] post_shift[p]) == pre_shift[p],
        post_work[k] == if has_bit == 1u8 { r_val } else { pre_work[k] },
        post_work[k + m] == if has_bit == 1u8 { 0u8 } else { r_val },
        forall|p: int| 0 <= p < n && p != k && p != k + m ==> (#[trigger] post_work[p]) == pre_work[p],
        forall|a: int| 0 <= a < orig_pos.len() - 1 ==> (#[trigger] orig_pos[a]) < orig_pos[a + 1],
        forall|a: int| 0 <= a < orig_pos.len() ==> a <= (#[trigger] orig_pos[a]) && orig_pos[a] < n,
        forall|j: int| 0 <= j < orig_pos.len() ==> {
            let d = (#[trigger] orig_pos[j]) - j;
            let p1 = j + (d - (d % m));
            let p2 = j + (d - (d % (2 * m)));
            let s = if p1 != p2 && p2 < k { p2 } else { p1 };
            let target = if p1 != p2 && p2 < k { d - (d % (2 * m)) } else { d - (d % m) };
            &&& 0 <= s < n
            &&& (pre_shift[s] as int) == target
            &&& pre_work[s] == expected_bytes[j]
        },
        forall|p: int| 0 <= p < n ==> (
            (exists|j: int| 0 <= j < orig_pos.len() && p == (#[trigger] spec_compaction_slot(orig_pos, m, k, j)))
            || (#[trigger] pre_shift[p]) == JSON_CT_EMPTY_SHIFT
        ),
    ensures
        forall|j: int| 0 <= j < orig_pos.len() ==> {
            let d = (#[trigger] orig_pos[j]) - j;
            let p1 = j + (d - (d % m));
            let p2 = j + (d - (d % (2 * m)));
            let s = if p1 != p2 && p2 < k + 1 { p2 } else { p1 };
            let target = if p1 != p2 && p2 < k + 1 { d - (d % (2 * m)) } else { d - (d % m) };
            &&& 0 <= s < n
            &&& (post_shift[s] as int) == target
            &&& post_work[s] == expected_bytes[j]
        },
        forall|p: int| 0 <= p < n ==> (
            (exists|j: int| 0 <= j < orig_pos.len() && p == (#[trigger] spec_compaction_slot(orig_pos, m, k + 1, j)))
            || (#[trigger] post_shift[p]) == JSON_CT_EMPTY_SHIFT
        ),
{
    assert(spec_strict_inc(orig_pos)) by { reveal(spec_strict_inc); }
    assert(spec_orig_bounds(orig_pos, n)) by { reveal(spec_orig_bounds); }
    assert(spec_slot_placed(orig_pos, expected_bytes, pre_shift, pre_work, n, m, k)) by {
        reveal(spec_slot_placed);
    }
    let j_src = lemma_compaction_source_at_km(
        orig_pos,
        expected_bytes,
        pre_shift,
        pre_work,
        n,
        k,
        m,
        log2_step,
        step_u16,
        not_step_u16,
        r_sh,
        r_val,
        not_empty,
        bit_m,
        has_bit,
        next_r_sh,
    );
    assert forall|j: int| 0 <= j < orig_pos.len() implies ({
        let d = (#[trigger] orig_pos[j]) - j;
        let p1 = j + (d - (d % m));
        let p2 = j + (d - (d % (2 * m)));
        let s = if p1 != p2 && p2 < k + 1 { p2 } else { p1 };
        let target = if p1 != p2 && p2 < k + 1 { d - (d % (2 * m)) } else { d - (d % m) };
        &&& 0 <= s < n
        &&& (post_shift[s] as int) == target
        &&& post_work[s] == expected_bytes[j]
    }) by {
        if has_bit == 1u8 {
            if j == j_src {
                assert(spec_compaction_slot(orig_pos, m, k + 1, j) == k);
                assert(post_shift[k] == next_r_sh);
                assert(post_work[k] == r_val);
            } else {
                let s = spec_compaction_slot(orig_pos, m, k, j);
                assert(spec_compaction_slot(orig_pos, m, k + 1, j) == s);
                assert(post_shift[s] == pre_shift[s]);
                assert(post_work[s] == pre_work[s]);
            }
        } else {
            let s = spec_compaction_slot(orig_pos, m, k, j);
            assert(spec_compaction_slot(orig_pos, m, k + 1, j) == s);
            assert(post_shift[s] == pre_shift[s]);
            assert(post_work[s] == pre_work[s]);
        }
    }
    assert forall|p: int| 0 <= p < n implies (
        (exists|j: int| 0 <= j < orig_pos.len() && p == (#[trigger] spec_compaction_slot(orig_pos, m, k + 1, j)))
        || (#[trigger] post_shift[p]) == JSON_CT_EMPTY_SHIFT
    ) by {
        if has_bit == 1u8 {
            if p == k {
                assert(0 <= j_src < orig_pos.len() && p == spec_compaction_slot(orig_pos, m, k + 1, j_src));
            } else if p == k + m {
                assert(post_shift[p] == JSON_CT_EMPTY_SHIFT);
            } else if post_shift[p] != JSON_CT_EMPTY_SHIFT {
                assert(pre_shift[p] == post_shift[p]);
                let ja = choose|a: int| 0 <= a < orig_pos.len() && p == (#[trigger] spec_compaction_slot(orig_pos, m, k, a));
                assert(ja != j_src);
                assert(p == spec_compaction_slot(orig_pos, m, k + 1, ja));
            }
        } else if post_shift[p] != JSON_CT_EMPTY_SHIFT {
            assert(pre_shift[p] == post_shift[p]);
            let ja = choose|a: int| 0 <= a < orig_pos.len() && p == (#[trigger] spec_compaction_slot(orig_pos, m, k, a));
            assert(p == spec_compaction_slot(orig_pos, m, k + 1, ja));
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
fn ct_shift_compaction_pass(
    work: &mut [u8],
    shift: &mut [u16],
    n: usize,
    step: usize,
    log2_step: u8,
    Ghost(expected_bytes): Ghost<Seq<u8>>,
    Ghost(orig_pos): Ghost<Seq<int>>,
)
    requires
        n <= 16384,
        n <= old(work)@.len(),
        n <= old(shift)@.len(),
        log2_step < 14,
        1 <= step,
        (step as u16) == (1u16 << (log2_step as u16)),
        step < n,
        expected_bytes.len() == orig_pos.len(),
        forall|k: int| 0 <= k < orig_pos.len() - 1 ==> (#[trigger] orig_pos[k]) < orig_pos[k + 1],
        forall|k: int| 0 <= k < orig_pos.len() ==> k <= (#[trigger] orig_pos[k]) && orig_pos[k] < n,
        forall|j: int| 0 <= j < orig_pos.len() ==> {
            let d = (#[trigger] orig_pos[j]) - j;
            let p = j + (d - (d % (step as int)));
            &&& 0 <= p < n
            &&& (old(shift)@[p] as int) == d - (d % (step as int))
            &&& old(work)@[p] == expected_bytes[j]
        },
        forall|p: int| 0 <= p < n ==> (
            (exists|j: int| 0 <= j < orig_pos.len() && p == j + (((#[trigger] orig_pos[j]) - j) - (((orig_pos[j]) - j) % (step as int))))
            || (#[trigger] old(shift)@[p]) == JSON_CT_EMPTY_SHIFT
        ),
    ensures
        final(work)@.len() == old(work)@.len(),
        final(shift)@.len() == old(shift)@.len(),
        forall|j: int| 0 <= j < orig_pos.len() ==> {
            let d = (#[trigger] orig_pos[j]) - j;
            let p2 = j + (d - (d % (2 * (step as int))));
            &&& 0 <= p2 < n
            &&& (final(shift)@[p2] as int) == d - (d % (2 * (step as int)))
            &&& final(work)@[p2] == expected_bytes[j]
        },
        forall|p: int| 0 <= p < n ==> (
            (exists|j: int| 0 <= j < orig_pos.len() && p == j + (((#[trigger] orig_pos[j]) - j) - (((orig_pos[j]) - j) % (2 * (step as int)))))
            || (#[trigger] final(shift)@[p]) == JSON_CT_EMPTY_SHIFT
        ),
{
    let limit = n - step;
    let step_u16 = step as u16;
    let not_step_u16 = 0xffffu16 - step_u16;
    proof {
        assert forall|j: int| 0 <= j < orig_pos.len() implies ({
            let d = (#[trigger] orig_pos[j]) - j;
            0 <= d - (d % (2 * (step as int)))
        }) by {
            let d = orig_pos[j] - j;
            assert(0 <= d);
            assert(0 <= d - (d % (2 * (step as int)))) by (nonlinear_arith)
                requires 0 <= d, step >= 1;
        }
        assert forall|p: int| 0 <= p < n implies (
            (exists|j: int| 0 <= j < orig_pos.len() && p == (#[trigger] spec_compaction_slot(orig_pos, step as int, 0, j)))
            || (#[trigger] shift@[p]) == JSON_CT_EMPTY_SHIFT
        ) by {
            if shift@[p] != JSON_CT_EMPTY_SHIFT {
                let ja = choose|a: int| 0 <= a < orig_pos.len() && p == a + (((#[trigger] orig_pos[a]) - a) - (((orig_pos[a]) - a) % (step as int)));
                let da = orig_pos[ja] - ja;
                assert(0 <= da - (da % (2 * (step as int))));
                assert(p == spec_compaction_slot(orig_pos, step as int, 0, ja));
            }
        }
    }
    let mut k: usize = 0;
    while k < limit
        invariant
            0 <= k <= limit,
            limit + step == n,
            n <= 16384,
            1 <= step < n,
            work@.len() == old(work)@.len(),
            shift@.len() == old(shift)@.len(),
            n <= work@.len(),
            n <= shift@.len(),
            log2_step < 14,
            step_u16 == step as u16,
            step_u16 == (1u16 << (log2_step as u16)),
            not_step_u16 == (0xffffu16 - step_u16) as u16,
            expected_bytes.len() == orig_pos.len(),
            forall|a: int| 0 <= a < orig_pos.len() - 1 ==> (#[trigger] orig_pos[a]) < orig_pos[a + 1],
            forall|a: int| 0 <= a < orig_pos.len() ==> a <= (#[trigger] orig_pos[a]) && orig_pos[a] < n,
            forall|j: int| 0 <= j < orig_pos.len() ==> {
                let d = (#[trigger] orig_pos[j]) - j;
                let p1 = j + (d - (d % (step as int)));
                let p2 = j + (d - (d % (2 * (step as int))));
                let s = if p1 != p2 && p2 < k { p2 } else { p1 };
                let target = if p1 != p2 && p2 < k { d - (d % (2 * (step as int))) } else { d - (d % (step as int)) };
                &&& 0 <= s < n
                &&& (shift@[s] as int) == target
                &&& work@[s] == expected_bytes[j]
            },
            forall|p: int| 0 <= p < n ==> (
                (exists|j: int| 0 <= j < orig_pos.len() && p == (#[trigger] spec_compaction_slot(orig_pos, step as int, k as int, j)))
                || (#[trigger] shift@[p]) == JSON_CT_EMPTY_SHIFT
            ),
        decreases limit - k,
    {
        let r_sh = shift[k + step];
        let r_val = work[k + step];
        let not_empty = ct_not1(ct_eq_u16(r_sh, JSON_CT_EMPTY_SHIFT));
        #[cfg_attr(verus_only, verifier::truncate)]
        let bit_m = ((r_sh >> (log2_step as u16)) & 1u16) as u8;
        assert(bit_m <= 1u8) by (bit_vector)
            requires
                bit_m == (((r_sh >> (log2_step as u16)) & 1u16) as u8);
        let has_bit = ct_and1(bit_m, not_empty);
        let next_r_sh = r_sh & not_step_u16;

        let ghost pre_shift = shift@;
        let ghost pre_work = work@;
        shift[k] = ct_select_u16(shift[k], next_r_sh, has_bit);
        work[k] = ct_select_u8(work[k], r_val, has_bit);
        shift[k + step] = ct_select_u16(r_sh, JSON_CT_EMPTY_SHIFT, has_bit);
        work[k + step] = ct_select_u8(r_val, 0u8, has_bit);

        proof {
            lemma_compaction_iter_step(
                orig_pos,
                expected_bytes,
                pre_shift,
                shift@,
                pre_work,
                work@,
                n as int,
                k as int,
                step as int,
                log2_step,
                step_u16,
                not_step_u16,
                r_sh,
                r_val,
                not_empty,
                bit_m,
                has_bit,
                next_r_sh,
            );
        }
        k += 1;
    }
    proof {
        let m = step as int;
        assert forall|j: int| 0 <= j < orig_pos.len() implies ({
            let d = (#[trigger] orig_pos[j]) - j;
            let p2 = j + (d - (d % (2 * m)));
            &&& 0 <= p2 < n
            &&& (shift@[p2] as int) == d - (d % (2 * m))
            &&& work@[p2] == expected_bytes[j]
        }) by {
            let d = orig_pos[j] - j;
            let p1 = j + (d - (d % m));
            let p2 = j + (d - (d % (2 * m)));
            lemma_compaction_step_arith(d, j, m, log2_step, step_u16, not_step_u16);
            if p1 != p2 {
                assert(p2 == p1 - m);
                assert(p2 < limit as int);
            }
        }
        assert forall|p: int| 0 <= p < n implies (
            (exists|j: int| 0 <= j < orig_pos.len() && p == j + (((#[trigger] orig_pos[j]) - j) - (((orig_pos[j]) - j) % (2 * m))))
            || (#[trigger] shift@[p]) == JSON_CT_EMPTY_SHIFT
        ) by {
            if shift@[p] != JSON_CT_EMPTY_SHIFT {
                let ja = choose|a: int| 0 <= a < orig_pos.len() && p == spec_compaction_slot(orig_pos, m, limit as int, a);
                let da = orig_pos[ja] - ja;
                let p1a = ja + (da - (da % m));
                let p2a = ja + (da - (da % (2 * m)));
                lemma_compaction_step_arith(da, ja, m, log2_step, step_u16, not_step_u16);
                if p1a != p2a {
                    assert(p2a < limit as int);
                }
                assert(p == p2a);
            }
        }
    }
}

/// Extract the first occurrence of `"<key>": "<value>"` in `json[..secret_len]` in constant time
/// (zero secret-dependent branches or memory addresses, caller-supplied `work`/`shift` scratch).
/// Returns `(found, value_len)` WITHOUT releasing `found` or `value_len`.
#[inline(never)]
pub fn json_extract_string_field_ct(
    json: &[u8],
    secret_len: usize,
    key: &[u8],
    out: &mut [u8],
    work: &mut [u8],
    shift: &mut [u16],
) -> (res: (bool, usize))
    requires
        json@.len() <= 16384,
        secret_len <= json@.len(),
        1 <= key@.len() <= 64,
        old(out)@.len() >= 1,
        old(work)@.len() >= json@.len(),
        old(shift)@.len() >= json@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(work)@.len() == old(work)@.len(),
        final(shift)@.len() == old(shift)@.len(),
        res.0 <==> spec_json_extract_string_field(json@.subrange(0, secret_len as int), key@, old(out)@.len() as nat).is_some(),
        res.0 ==> {
            let expected = spec_json_extract_string_field(json@.subrange(0, secret_len as int), key@, old(out)@.len() as nat).unwrap();
            &&& res.1 == expected.len()
            &&& res.1 <= final(out)@.len()
            &&& final(out)@.subrange(0, res.1 as int) =~= expected
        },
        !res.0 ==> res.1 == 0,
{
    let n = json.len();
    let klen = key.len();
    let out_cap = out.len();

    let mut mode: u8 = 0; // 0=SEEK, 1=KEY, 2=WAIT_COLON, 3=WAIT_VAL_Q, 4=IN_VAL, 5=VAL_ESC, 6=DONE, 7=SKIP_STR, 8=SKIP_STR_ESC
    let mut k_pos: usize = 0;
    let mut vlen: usize = 0;
    let mut overflow: u8 = 0;
    let mut found: u8 = 0;

    let ghost active_json = json@.subrange(0, secret_len as int);
    let ghost mut orig_pos: Seq<int> = Seq::empty();
    let ghost mut st = SpecJsonState {
        mode: 0,
        k_pos: 0,
        vlen: 0,
        overflow: false,
        found: false,
        out_bytes: Seq::empty(),
    };

    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == json@.len(),
            n <= 16384,
            secret_len <= n,
            klen == key@.len(),
            1 <= klen <= 64,
            out_cap == out@.len(),
            out_cap >= 1,
            work@.len() == old(work)@.len(),
            shift@.len() == old(shift)@.len(),
            work@.len() >= n,
            shift@.len() >= n,
            overflow <= 1u8,
            found <= 1u8,
            mode <= 8u8,
            k_pos <= klen,
            vlen <= i,
            vlen <= out_cap,
            vlen <= 16384,
            (st.mode <= 3 || st.mode >= 7) ==> (st.vlen == 0 && st.out_bytes.len() == 0 && !st.overflow && !st.found),
            (st.mode <= 5 || st.mode >= 7) ==> (!st.overflow && !st.found),
            st.found ==> !st.overflow,
            active_json =~= json@.subrange(0, secret_len as int),
            st == spec_json_run(json@.subrange(0, if i <= secret_len { i as int } else { secret_len as int }), key@, out_cap as nat),
            mode == (st.mode as u8),
            k_pos == st.k_pos,
            mode != 1u8 ==> k_pos == 0,
            vlen == st.vlen,
            overflow == if st.overflow { 1u8 } else { 0u8 },
            found == if st.found { 1u8 } else { 0u8 },
            orig_pos.len() == st.vlen,
            st.out_bytes.len() == st.vlen,
            forall|a: int| 0 <= a < orig_pos.len() - 1 ==> (#[trigger] orig_pos[a]) < orig_pos[a + 1],
            forall|a: int| 0 <= a < orig_pos.len() ==> a <= (#[trigger] orig_pos[a]) && orig_pos[a] < i,
            forall|a: int| 0 <= a < orig_pos.len() ==> {
                let p = #[trigger] orig_pos[a];
                &&& work@[p] == st.out_bytes[a]
                &&& shift@[p] == (p - a) as u16
            },
            forall|p: int| 0 <= p < i ==> (
                (exists|a: int| 0 <= a < orig_pos.len() && (#[trigger] orig_pos[a]) == p)
                || (#[trigger] shift@[p]) == JSON_CT_EMPTY_SHIFT
            ),
        decreases n - i,
    {
        let active = ct_lt_usize(i, secret_len);
        let b = json[i];
        let is_q = ct_eq_u8(b, 0x22u8);
        let is_colon = ct_eq_u8(b, 0x3au8);
        let is_bs = ct_eq_u8(b, 0x5cu8);
        let is_ws = ct_or1(
            ct_or1(ct_eq_u8(b, 0x20u8), ct_eq_u8(b, 0x09u8)),
            ct_or1(ct_eq_u8(b, 0x0au8), ct_eq_u8(b, 0x0du8)),
        );

        let eq_m0 = ct_eq_u8(mode, 0);
        let eq_m1 = ct_eq_u8(mode, 1);
        let eq_m2 = ct_eq_u8(mode, 2);
        let eq_m3 = ct_eq_u8(mode, 3);
        let eq_m4 = ct_eq_u8(mode, 4);
        let eq_m5 = ct_eq_u8(mode, 5);
        let _eq_m6 = ct_eq_u8(mode, 6);
        let eq_m7 = ct_eq_u8(mode, 7);
        let eq_m8 = ct_eq_u8(mode, 8);

        let mut k_ch_match: u8 = 0;
        let mut k: usize = 0;
        while k < klen
            invariant
                0 <= k <= klen,
                klen == key@.len(),
                klen <= 64,
                k_pos <= klen,
                k_ch_match <= 1u8,
                k_ch_match == if (k_pos < k && b == key@[k_pos as int]) { 1u8 } else { 0u8 },
            decreases klen - k,
        {
            k_ch_match = ct_or1(k_ch_match, ct_and1(ct_eq_usize(k_pos, k), ct_eq_u8(b, key[k])));
            k += 1;
        }
        let k_at_end = ct_eq_usize(k_pos, klen);
        let cap_eff: usize = if out_cap <= 16384 { out_cap } else { 16384 };
        let fits = ct_lt_usize(vlen, cap_eff);

        let mut esc_ch = b;
        esc_ch = ct_select_u8(esc_ch, 0x0au8, ct_eq_u8(b, 0x6eu8));
        esc_ch = ct_select_u8(esc_ch, 0x0du8, ct_eq_u8(b, 0x72u8));
        esc_ch = ct_select_u8(esc_ch, 0x09u8, ct_eq_u8(b, 0x74u8));
        esc_ch = ct_select_u8(esc_ch, 0x08u8, ct_eq_u8(b, 0x62u8));
        esc_ch = ct_select_u8(esc_ch, 0x0cu8, ct_eq_u8(b, 0x66u8));

        // m0: SEEK
        let m0_mode = ct_select_u8(0u8, 1u8, is_q);
        // m1: KEY
        let m1_inc = ct_and1(ct_not1(k_at_end), k_ch_match);
        let m1_done_q = ct_and1(k_at_end, is_q);
        let m1_close_q = ct_and1(ct_and1(ct_not1(k_at_end), ct_not1(k_ch_match)), is_q);
        let m1_non_match = ct_select_u8(7u8, 8u8, is_bs);
        let m1_mode = ct_select_u8(
            ct_select_u8(ct_select_u8(m1_non_match, 2u8, m1_done_q), 0u8, m1_close_q),
            1u8,
            m1_inc,
        );
        let m1_kpos = ct_select_usize(0, k_pos + 1, m1_inc);
        // m2: WAIT_COLON
        let m2_stay = is_ws;
        let m2_colon = ct_and1(ct_not1(is_ws), is_colon);
        let m2_q = ct_and1(ct_and1(ct_not1(is_ws), ct_not1(is_colon)), is_q);
        let m2_mode = ct_select_u8(
            ct_select_u8(ct_select_u8(0u8, 1u8, m2_q), 3u8, m2_colon),
            2u8,
            m2_stay,
        );
        // m3: WAIT_VAL_Q
        let m3_stay = is_ws;
        let m3_q = ct_and1(ct_not1(is_ws), is_q);
        let m3_mode = ct_select_u8(ct_select_u8(0u8, 4u8, m3_q), 3u8, m3_stay);
        // m4: IN_VAL
        let m4_close = is_q;
        let m4_esc = ct_and1(ct_not1(is_q), is_bs);
        let m4_data = ct_and1(ct_not1(is_q), ct_not1(is_bs));
        let m4_push = ct_and1(m4_data, fits);
        let m4_ovf = ct_and1(m4_data, ct_not1(fits));
        let m4_mode = ct_select_u8(
            ct_select_u8(ct_select_u8(4u8, 5u8, m4_esc), 6u8, m4_close),
            6u8,
            m4_ovf,
        );
        // m5: VAL_ESC
        let m5_push = fits;
        let m5_ovf = ct_not1(fits);
        let m5_mode = ct_select_u8(4u8, 6u8, m5_ovf);
        // m7: SKIP_STR
        let m7_non_q = ct_select_u8(7u8, 8u8, is_bs);
        let m7_mode = ct_select_u8(m7_non_q, 0u8, is_q);
        // m8: SKIP_STR_ESC
        let m8_mode = 7u8;

        let mut next_mode = ct_select_u8(6u8, m0_mode, eq_m0);
        next_mode = ct_select_u8(next_mode, m1_mode, eq_m1);
        next_mode = ct_select_u8(next_mode, m2_mode, eq_m2);
        next_mode = ct_select_u8(next_mode, m3_mode, eq_m3);
        next_mode = ct_select_u8(next_mode, m4_mode, eq_m4);
        next_mode = ct_select_u8(next_mode, m5_mode, eq_m5);
        next_mode = ct_select_u8(next_mode, m7_mode, eq_m7);
        next_mode = ct_select_u8(next_mode, m8_mode, eq_m8);
        let next_kpos = ct_select_usize(0, m1_kpos, eq_m1);
        let emit_here = ct_and1(active, ct_or1(ct_and1(eq_m4, m4_push), ct_and1(eq_m5, m5_push)));
        let emit_ovf = ct_and1(active, ct_or1(ct_and1(eq_m4, m4_ovf), ct_and1(eq_m5, m5_ovf)));
        let emit_byte = ct_select_u8(b, esc_ch, eq_m5);

        let prev_vlen = vlen;
        let next_vlen = vlen + (emit_here as usize);
        let next_overflow = ct_or1(overflow, emit_ovf);
        let close_found = ct_and1(ct_and1(active, eq_m4), ct_and1(m4_close, ct_not1(overflow)));
        let next_found = ct_select_u8(ct_or1(found, close_found), 0u8, emit_ovf);

        mode = ct_select_u8(mode, next_mode, active);
        k_pos = ct_select_usize(k_pos, next_kpos, active);
        vlen = next_vlen;
        overflow = next_overflow;
        found = ct_select_u8(found, next_found, active);

        let dist_u16 = (i - prev_vlen) as u16;
        work[i] = ct_select_u8(0u8, emit_byte, emit_here);
        shift[i] = ct_select_u16(JSON_CT_EMPTY_SHIFT, dist_u16, emit_here);

        proof {
            let ghost prev_shift = shift@;
            let ghost prev_orig = orig_pos;
            if active == 1u8 {
                let prev_slice = json@.subrange(0, i as int);
                let cur_slice = json@.subrange(0, (i + 1) as int);
                assert(cur_slice.subrange(0, i as int) =~= prev_slice);
                st = spec_json_step(st, b, key@, out_cap as nat);
                assert(st == spec_json_run(cur_slice, key@, out_cap as nat));
                if emit_here == 1u8 {
                    orig_pos = orig_pos.push(i as int);
                }
            }
            assert forall|p: int| 0 <= p < (i as int) + 1 implies (
                (exists|a: int| 0 <= a < orig_pos.len() && (#[trigger] orig_pos[a]) == p)
                || (#[trigger] shift@[p]) == JSON_CT_EMPTY_SHIFT
            ) by {
                if p == i as int {
                    if emit_here == 1u8 {
                        let a = (orig_pos.len() - 1) as int;
                        assert(0 <= a < orig_pos.len() && orig_pos[a] == p);
                    }
                } else if prev_shift[p] != JSON_CT_EMPTY_SHIFT {
                    let a = choose|k: int| 0 <= k < prev_orig.len() && (#[trigger] prev_orig[k]) == p;
                    assert(0 <= a < orig_pos.len() && orig_pos[a] == p);
                }
            }
        }
        i += 1;
    }

    proof {
        assert(json@.subrange(0, if n <= secret_len { n as int } else { secret_len as int }) =~= active_json);
        lemma_pow2_eq_shift(0u8, 1usize);
    }

    let mut log2_step: u8 = 0;
    let mut step: usize = 1;
    while log2_step < 14
        invariant
            0 <= log2_step <= 14,
            step == spec_pow2(log2_step as nat),
            1 <= step <= 16384,
            (step as u16) == (1u16 << (log2_step as u16)),
            n <= 16384,
            n == json@.len(),
            work@.len() == old(work)@.len(),
            shift@.len() == old(shift)@.len(),
            work@.len() >= n,
            shift@.len() >= n,
            st.found ==> !st.overflow,
            orig_pos.len() == st.vlen,
            st.out_bytes.len() == st.vlen,
            forall|a: int| 0 <= a < orig_pos.len() - 1 ==> (#[trigger] orig_pos[a]) < orig_pos[a + 1],
            forall|a: int| 0 <= a < orig_pos.len() ==> a <= (#[trigger] orig_pos[a]) && orig_pos[a] < n,
            forall|j: int| 0 <= j < orig_pos.len() ==> {
                let d = (#[trigger] orig_pos[j]) - j;
                let p = j + (d - (d % (step as int)));
                &&& 0 <= p < n
                &&& (shift@[p] as int) == d - (d % (step as int))
                &&& work@[p] == st.out_bytes[j]
            },
            forall|p: int| 0 <= p < n ==> (
                (exists|j: int| 0 <= j < orig_pos.len() && p == j + (((#[trigger] orig_pos[j]) - j) - (((orig_pos[j]) - j) % (step as int))))
                || (#[trigger] shift@[p]) == JSON_CT_EMPTY_SHIFT
            ),
        decreases 14 - log2_step,
    {
        if step < n {
            ct_shift_compaction_pass(
                work,
                shift,
                n,
                step,
                log2_step,
                Ghost(st.out_bytes),
                Ghost(orig_pos),
            );
        } else {
            proof {
                assert forall|j: int| 0 <= j < orig_pos.len() implies ({
                    let d = (#[trigger] orig_pos[j]) - j;
                    (d % (step as int) == d) && (d % ((2 * step) as int) == d)
                }) by {
                    let d = orig_pos[j] - j;
                    assert(0 <= d < n <= step);
                    assert(d % (step as int) == d) by (nonlinear_arith)
                        requires 0 <= d < (step as int);
                    assert(d % ((2 * step) as int) == d) by (nonlinear_arith)
                        requires 0 <= d < (step as int), (step as int) >= 1;
                }
            }
        }
        proof {
            lemma_pow2_eq_shift((log2_step + 1) as u8, (step * 2) as usize);
        }
        log2_step += 1;
        step = step * 2;
    }

    proof {
        lemma_pow2_bounds(14);
        assert(step == 16384);
        assert forall|j: int| 0 <= j < st.vlen implies (#[trigger] work@[j]) == st.out_bytes[j] by {
            let d = orig_pos[j] - j;
            assert(0 <= d < n <= 16384);
            assert(d % 16384 == d) by (nonlinear_arith) requires 0 <= d < 16384;
            assert(j + (d - (d % 16384)) == j);
        }
    }

    let ok_flag = ct_and1(found, ct_not1(overflow));
    let copy_n = if n < out_cap { n } else { out_cap };
    let mut m: usize = 0;
    while m < copy_n
        invariant
            0 <= m <= copy_n,
            copy_n <= n,
            copy_n <= out_cap,
            n <= 16384,
            n == json@.len(),
            out@.len() == out_cap,
            work@.len() == old(work)@.len(),
            shift@.len() == old(shift)@.len(),
            work@.len() >= n,
            shift@.len() >= n,
            vlen == st.vlen,
            st.out_bytes.len() == st.vlen,
            vlen <= n,
            vlen <= out_cap,
            ok_flag <= 1u8,
            ok_flag == if st.found { 1u8 } else { 0u8 },
            forall|j: int| 0 <= j < st.vlen && j < st.out_bytes.len() ==> (#[trigger] work@[j]) == st.out_bytes[j],
            forall|j: int| 0 <= j < m && j < st.vlen && j < st.out_bytes.len() && st.found ==> (#[trigger] out@[j]) == st.out_bytes[j],
        decreases copy_n - m,
    {
        let keep_m = ct_and1(ok_flag, ct_lt_usize(m, vlen));
        out[m] = ct_select_u8(0u8, work[m], keep_m);
        m += 1;
    }

    let mut z: usize = 0;
    while z < n
        invariant
            0 <= z <= n,
            n <= work@.len(),
            n <= shift@.len(),
            out@.len() == out_cap,
            work@.len() == old(work)@.len(),
            shift@.len() == old(shift)@.len(),
        decreases n - z,
    {
        work[z] = 0;
        shift[z] = 0;
        z += 1;
    }

    let final_len = ct_select_usize(0, vlen, ok_flag);
    ((ok_flag != 0), final_len)
}

} // verus!
