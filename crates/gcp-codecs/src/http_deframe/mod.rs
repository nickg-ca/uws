//! Constant-time HTTP/1.1 response and chunked transfer-encoding deframer.

pub mod spec;

use vstd::prelude::*;

use crate::ct::{
    ct_and1, ct_eq_u8, ct_eq_u16, ct_eq_usize, ct_in_range_u8, ct_lt_u8, ct_lt_u16, ct_lt_usize,
    ct_not1, ct_or1, ct_select_u8, ct_select_u16, ct_select_usize,
};
#[cfg(verus_only)]
use crate::gcp_http::spec_http_status_code;
use spec::SpecHttpState;
pub use spec::{HttpFramingDesc, MAX_HTTP_CHUNKS, MAX_HTTP_RESP_LEN};
#[cfg(verus_only)]
pub use spec::{
    SpecHttpFraming, lemma_spec_http_deframe_complete_sound, spec_ascii_to_lower,
    spec_chunked_word, spec_cl_prefix, spec_concat_chunks, spec_hex_nibble, spec_http_chunk_step,
    spec_http_deframe, spec_http_finalize, spec_http_hdr_step, spec_http_init_state, spec_http_run,
    spec_http_status_step, spec_http_step, spec_http_with_status, spec_http1_lit,
    spec_step_chunked_word, spec_step_prefix_15, spec_step_prefix_18, spec_sum_chunk_lens,
    spec_te_prefix,
};
#[cfg(verus_only)]
use spec::{
    lemma_spec_http_char_bounds, lemma_spec_http_run_sound, lemma_sum_chunk_lens_ext,
    lemma_sum_chunk_lens_mono,
};

verus! {

#[inline]
fn ct_ascii_to_lower(b: u8) -> (out: u8)
    ensures
        out == spec_ascii_to_lower(b),
{
    proof { reveal(spec_ascii_to_lower); }
    let is_upper = ct_in_range_u8(b, 0x41u8, 0x5au8);
    #[cfg_attr(verus_only, verifier::truncate)]
    let low = (((b as u16 + 0x20u16) as u16) & 0xffu16) as u8;
    assert(is_upper == 1u8 ==> low == ((b + 0x20u8) as u8)) by (bit_vector)
        requires
            is_upper == if b >= 0x41u8 && b <= 0x5au8 { 1u8 } else { 0u8 },
            low == ((((b as u16 + 0x20u16) as u16) & 0xffu16) as u8),
    ;
    ct_select_u8(b, low, is_upper)
}

#[inline]
fn ct_hex_nibble(b: u8) -> (r: (u8, u8))
    ensures
        r.1 <= 1u8,
        r.0 < 16u8,
        (r.1 == 1u8) <==> spec_hex_nibble(b).is_some(),
        r.1 == 1u8 ==> Some(r.0) == spec_hex_nibble(b),
{
    proof { reveal(spec_hex_nibble); }
    let d_dig = ct_in_range_u8(b, 0x30u8, 0x39u8);
    let d_low = ct_in_range_u8(b, 0x61u8, 0x66u8);
    let d_up = ct_in_range_u8(b, 0x41u8, 0x46u8);
    #[cfg_attr(verus_only, verifier::truncate)]
    let v_dig = (((b as u16 + 256u16 - 0x30u16) as u16) & 0xffu16) as u8;
    #[cfg_attr(verus_only, verifier::truncate)]
    let v_low = (((b as u16 + 256u16 - 0x61u16 + 10u16) as u16) & 0xffu16) as u8;
    #[cfg_attr(verus_only, verifier::truncate)]
    let v_up = (((b as u16 + 256u16 - 0x41u16 + 10u16) as u16) & 0xffu16) as u8;
    assert(
        (d_dig == 1u8 ==> v_dig < 10u8 && v_dig == ((b - 0x30u8) as u8))
        && (d_low == 1u8 ==> v_low < 16u8 && v_low == ((b - 0x61u8 + 10u8) as u8))
        && (d_up == 1u8 ==> v_up < 16u8 && v_up == ((b - 0x41u8 + 10u8) as u8))
    ) by (bit_vector)
        requires
            d_dig == if b >= 0x30u8 && b <= 0x39u8 { 1u8 } else { 0u8 },
            d_low == if b >= 0x61u8 && b <= 0x66u8 { 1u8 } else { 0u8 },
            d_up == if b >= 0x41u8 && b <= 0x46u8 { 1u8 } else { 0u8 },
            v_dig == ((((b as u16 + 256u16 - 0x30u16) as u16) & 0xffu16) as u8),
            v_low == ((((b as u16 + 256u16 - 0x61u16 + 10u16) as u16) & 0xffu16) as u8),
            v_up == ((((b as u16 + 256u16 - 0x41u16 + 10u16) as u16) & 0xffu16) as u8),
    ;
    let mut ok = ct_select_u8(0u8, 1u8, d_up);
    ok = ct_select_u8(ok, 1u8, d_low);
    ok = ct_select_u8(ok, 1u8, d_dig);
    let mut val = ct_select_u8(0u8, v_up, d_up);
    val = ct_select_u8(val, v_low, d_low);
    val = ct_select_u8(val, v_dig, d_dig);
    (val, ok)
}

#[inline]
fn ct_step_prefix_18(state: u8, b_low: u8) -> (next: u8)
    ensures
        next == spec_step_prefix_18(state, b_low),
        next <= 18u8 || next == 255u8,
{
    proof { reveal(spec_step_prefix_18); }
    let pfx: [u8; 18] = [
        0x74, 0x72, 0x61, 0x6e, 0x73, 0x66, 0x65, 0x72, 0x2d,
        0x65, 0x6e, 0x63, 0x6f, 0x64, 0x69, 0x6e, 0x67, 0x3a,
    ];
    let mut cand: u8 = 255;
    let mut k: u8 = 0;
    while k < 18
        invariant
            0 <= k <= 18,
            pfx@ =~= spec_te_prefix(),
            cand == if state < k && b_low == spec_te_prefix()[state as int] {
                (state + 1u8) as u8
            } else {
                255u8
            },
        decreases 18 - k,
    {
        let hit = ct_and1(ct_eq_u8(state, k), ct_eq_u8(b_low, pfx[k as usize]));
        cand = ct_select_u8(cand, k + 1, hit);
        k += 1;
    }
    ct_select_u8(cand, 18u8, ct_eq_u8(state, 18))
}

#[inline]
fn ct_step_prefix_15(state: u8, b_low: u8) -> (next: u8)
    ensures
        next == spec_step_prefix_15(state, b_low),
        next <= 15u8 || next == 255u8,
{
    proof { reveal(spec_step_prefix_15); }
    let pfx: [u8; 15] = [
        0x63, 0x6f, 0x6e, 0x74, 0x65, 0x6e, 0x74, 0x2d,
        0x6c, 0x65, 0x6e, 0x67, 0x74, 0x68, 0x3a,
    ];
    let mut cand: u8 = 255;
    let mut k: u8 = 0;
    while k < 15
        invariant
            0 <= k <= 15,
            pfx@ =~= spec_cl_prefix(),
            cand == if state < k && b_low == spec_cl_prefix()[state as int] {
                (state + 1u8) as u8
            } else {
                255u8
            },
        decreases 15 - k,
    {
        let hit = ct_and1(ct_eq_u8(state, k), ct_eq_u8(b_low, pfx[k as usize]));
        cand = ct_select_u8(cand, k + 1, hit);
        k += 1;
    }
    ct_select_u8(cand, 15u8, ct_eq_u8(state, 15))
}

#[inline]
fn ct_step_chunked_word(cm: u8, b_low: u8) -> (next: u8)
    ensures
        next <= 8u8,
        next == spec_step_chunked_word(cm, b_low),
{
    proof { reveal(spec_step_chunked_word); }
    let lit: [u8; 7] = [0x63, 0x68, 0x75, 0x6e, 0x6b, 0x65, 0x64];
    let is_ows = ct_or1(ct_eq_u8(b_low, 0x20u8), ct_eq_u8(b_low, 0x09u8));
    let mut adv: u8 = 0;
    let mut k: u8 = 0;
    while k < 7
        invariant
            0 <= k <= 7,
            adv <= 1u8,
            lit@ =~= spec_chunked_word(),
            adv == if cm < k && b_low == spec_chunked_word()[cm as int] { 1u8 } else { 0u8 },
        decreases 7 - k,
    {
        adv = ct_or1(adv, ct_and1(ct_eq_u8(cm, k), ct_eq_u8(b_low, lit[k as usize])));
        k += 1;
    }
    let cm_eq0 = ct_eq_u8(cm, 0u8);
    let cm_lt7 = ct_lt_u8(cm, 7u8);
    let cm_eq7 = ct_eq_u8(cm, 7u8);
    let cm_safe = ct_select_u8(0u8, cm, cm_lt7);
    let adv_val = ct_select_u8(8u8, cm_safe + 1u8, cm_lt7);
    let s0 = ct_select_u8(ct_select_u8(8u8, 1u8, adv), 0u8, is_ows);
    let s16 = ct_select_u8(8u8, adv_val, adv);
    let s7 = ct_select_u8(8u8, 7u8, is_ows);
    let mut out = ct_select_u8(8u8, s7, cm_eq7);
    out = ct_select_u8(out, s16, cm_lt7);
    out = ct_select_u8(out, s0, cm_eq0);
    out
}

fn store_chunk_desc_ct(
    offs: &mut [usize; MAX_HTTP_CHUNKS],
    lens: &mut [usize; MAX_HTTP_CHUNKS],
    target_idx: usize,
    off_val: usize,
    len_val: usize,
    do_write: u8,
)
    requires
        do_write <= 1u8,
        target_idx <= MAX_HTTP_CHUNKS,
        do_write == 1u8 ==> target_idx < MAX_HTTP_CHUNKS,
        off_val <= MAX_HTTP_RESP_LEN,
        len_val <= MAX_HTTP_RESP_LEN,
        forall|k: int| 0 <= k < MAX_HTTP_CHUNKS ==> (
            old(offs)@[k] <= MAX_HTTP_RESP_LEN && old(lens)@[k] <= MAX_HTTP_RESP_LEN
        ),
    ensures
        forall|k: int| 0 <= k < MAX_HTTP_CHUNKS ==> (
            final(offs)@[k] <= MAX_HTTP_RESP_LEN && final(lens)@[k] <= MAX_HTTP_RESP_LEN
        ),
        do_write == 1u8 ==> final(offs)@[target_idx as int] == off_val && final(lens)@[target_idx as int] == len_val,
        forall|k: int| 0 <= k < MAX_HTTP_CHUNKS && k != target_idx ==> (
            final(offs)@[k] == old(offs)@[k] && final(lens)@[k] == old(lens)@[k]
        ),
        do_write == 0u8 ==> (final(offs)@ =~= old(offs)@ && final(lens)@ =~= old(lens)@),
{
    let mut c: usize = 0;
    while c < MAX_HTTP_CHUNKS
        invariant
            0 <= c <= MAX_HTTP_CHUNKS,
            do_write <= 1u8,
            target_idx <= MAX_HTTP_CHUNKS,
            do_write == 1u8 ==> target_idx < MAX_HTTP_CHUNKS,
            off_val <= MAX_HTTP_RESP_LEN,
            len_val <= MAX_HTTP_RESP_LEN,
            forall|k: int| 0 <= k < MAX_HTTP_CHUNKS ==> (
                offs@[k] <= MAX_HTTP_RESP_LEN && lens@[k] <= MAX_HTTP_RESP_LEN
            ),
            forall|k: int| 0 <= k < c && k == target_idx && do_write == 1u8 ==> (
                offs@[k] == off_val && lens@[k] == len_val
            ),
            forall|k: int| 0 <= k < MAX_HTTP_CHUNKS && (k >= c || k != target_idx || do_write == 0u8) ==> (
                offs@[k] == old(offs)@[k] && lens@[k] == old(lens)@[k]
            ),
        decreases MAX_HTTP_CHUNKS - c,
    {
        let wr = ct_and1(do_write, ct_eq_usize(c, target_idx));
        offs[c] = ct_select_usize(offs[c], off_val, wr);
        lens[c] = ct_select_usize(lens[c], len_val, wr);
        c += 1;
    }
}

struct HttpDeScalars {
    phase: u8,
    status_ok: u8,
    status_acc: u16,
    in_status_line: u8,
    at_line_start: u8,
    empty_line_cr: u8,
    prev_was_cr: u8,
    found_hdr: u8,
    hdr_end: usize,
    te_state: u8,
    cl_state: u8,
    te_cm: u8,
    te_found_line: u8,
    first_te_done: u8,
    is_chunked: u8,
    te_bad: u8,
    first_cl_done: u8,
    has_cl: u8,
    cl_bad: u8,
    cl_tmp: usize,
    cl_has_digit: u8,
    cl_trailing_ws: u8,
    cl_line_bad: u8,
    content_length: usize,
    cur_chunk_len: usize,
    hex_nonempty: u8,
    chunk_rem: usize,
    chunk_count: usize,
    body_total_len: usize,
    chunk_err: u8,
    too_many_chunks: u8,
    chunk_done: u8,
    missing_framing: u8,
}

impl HttpDeScalars {
    spec fn wf(self) -> bool {
        &&& self.status_ok <= 1u8
        &&& self.status_acc <= 999u16
        &&& self.in_status_line <= 1u8
        &&& self.at_line_start <= 1u8
        &&& self.empty_line_cr <= 1u8
        &&& self.prev_was_cr <= 1u8
        &&& self.found_hdr <= 1u8
        &&& self.hdr_end <= MAX_HTTP_RESP_LEN
        &&& (self.te_state <= 18u8 || self.te_state == 255u8)
        &&& (self.cl_state <= 15u8 || self.cl_state == 255u8)
        &&& self.te_cm <= 8u8
        &&& self.te_found_line <= 1u8
        &&& self.first_te_done <= 1u8
        &&& self.is_chunked <= 1u8
        &&& self.te_bad <= 1u8
        &&& self.first_cl_done <= 1u8
        &&& self.has_cl <= 1u8
        &&& self.cl_bad <= 1u8
        &&& self.cl_tmp <= 0x3fff_ffffusize
        &&& self.cl_has_digit <= 1u8
        &&& self.cl_trailing_ws <= 1u8
        &&& self.cl_line_bad <= 1u8
        &&& self.content_length <= 0x3fff_ffffusize
        &&& self.cur_chunk_len <= MAX_HTTP_RESP_LEN
        &&& self.hex_nonempty <= 1u8
        &&& self.chunk_rem <= MAX_HTTP_RESP_LEN
        &&& self.chunk_count <= MAX_HTTP_CHUNKS
        &&& self.body_total_len <= MAX_HTTP_RESP_LEN
        &&& self.chunk_err <= 1u8
        &&& self.too_many_chunks <= 1u8
        &&& self.chunk_done <= 1u8
        &&& self.missing_framing <= 1u8
        &&& self.phase <= 13u8
    }

    #[verifier::opaque]
    spec fn matches_state(self, st: SpecHttpState, offs: Seq<usize>, lens: Seq<usize>) -> bool {
        &&& self.phase == st.phase
        &&& (self.status_ok == 1u8) == st.status_ok
        &&& self.status_acc == st.status_acc
        &&& (self.in_status_line == 1u8) == st.in_status_line
        &&& (self.at_line_start == 1u8) == st.at_line_start
        &&& (self.empty_line_cr == 1u8) == st.empty_line_cr
        &&& (self.prev_was_cr == 1u8) == st.prev_was_cr
        &&& (self.found_hdr == 1u8) == st.found_hdr
        &&& self.hdr_end == st.hdr_end
        &&& self.te_state == st.te_state
        &&& self.cl_state == st.cl_state
        &&& self.te_cm == st.te_cm
        &&& (self.te_found_line == 1u8) == st.te_found_line
        &&& (self.first_te_done == 1u8) == st.first_te_done
        &&& (self.is_chunked == 1u8) == st.is_chunked
        &&& (self.te_bad == 1u8) == st.te_bad
        &&& (self.first_cl_done == 1u8) == st.first_cl_done
        &&& (self.has_cl == 1u8) == st.has_cl
        &&& (self.cl_bad == 1u8) == st.cl_bad
        &&& self.cl_tmp == st.cl_tmp
        &&& (self.cl_has_digit == 1u8) == st.cl_has_digit
        &&& (self.cl_trailing_ws == 1u8) == st.cl_trailing_ws
        &&& (self.cl_line_bad == 1u8) == st.cl_line_bad
        &&& self.content_length == st.content_length
        &&& self.cur_chunk_len == st.cur_chunk_len
        &&& (self.hex_nonempty == 1u8) == st.hex_nonempty
        &&& self.chunk_rem == st.chunk_rem
        &&& self.chunk_count == st.chunk_count
        &&& offs =~= st.chunk_offs
        &&& lens =~= st.chunk_lens
        &&& self.body_total_len == st.body_total_len
        &&& (self.chunk_err == 1u8) == st.chunk_err
        &&& (self.too_many_chunks == 1u8) == st.too_many_chunks
        &&& (self.chunk_done == 1u8) == st.chunk_done
        &&& (self.missing_framing == 1u8) == st.missing_framing
    }
}

#[inline(always)]
fn http_deframe_status_step(
    sc: &mut HttpDeScalars,
    i: usize,
    b: u8,
    active: u8,
)
    requires
        old(sc).status_ok <= 1u8,
        old(sc).status_acc <= 999u16,
        i <= 9 ==> old(sc).status_acc == 0u16,
        i == 10 ==> old(sc).status_acc <= 900u16,
        i == 11 ==> old(sc).status_acc <= 990u16,
        active <= 1u8,
    ensures
        final(sc).status_ok <= 1u8,
        final(sc).status_acc <= 999u16,
        i <= 9 ==> final(sc).status_acc <= 900u16,
        i == 10 ==> final(sc).status_acc <= 990u16,
        active == 0u8 ==> (final(sc).status_ok == old(sc).status_ok && final(sc).status_acc == old(sc).status_acc),
        active == 1u8 ==> {
            let (ok1, acc1) = spec_http_status_step(old(sc).status_ok == 1u8, old(sc).status_acc, i as int, b);
            (final(sc).status_ok == 1u8) == ok1 && final(sc).status_acc == acc1
        },
        *final(sc) == (HttpDeScalars { status_ok: final(sc).status_ok, status_acc: final(sc).status_acc, ..*old(sc) }),
{
    let lit_http1: [u8; 7] = [0x48, 0x54, 0x54, 0x50, 0x2f, 0x31, 0x2e];
    let mut pfx_match: u8 = 1;
    if i < 7 {
        pfx_match = ct_eq_u8(b, lit_http1[i]);
    } else if i == 7 {
        pfx_match = ct_or1(ct_eq_u8(b, 0x30u8), ct_eq_u8(b, 0x31u8));
    } else if i == 8 {
        pfx_match = ct_eq_u8(b, 0x20u8);
    } else if i == 9 {
        let is_d = ct_in_range_u8(b, 0x31u8, 0x39u8);
        pfx_match = is_d;
        let b_safe = ct_select_u8(0x30u8, b, is_d);
        let d = b_safe - 0x30u8;
        sc.status_acc = ct_select_u16(sc.status_acc, (d as u16) * 100u16, active);
    } else if i == 10 {
        let is_d = ct_in_range_u8(b, 0x30u8, 0x39u8);
        pfx_match = is_d;
        let b_safe = ct_select_u8(0x30u8, b, is_d);
        let d = b_safe - 0x30u8;
        sc.status_acc = ct_select_u16(sc.status_acc, sc.status_acc + (d as u16) * 10u16, active);
    } else if i == 11 {
        let is_d = ct_in_range_u8(b, 0x30u8, 0x39u8);
        pfx_match = is_d;
        let b_safe = ct_select_u8(0x30u8, b, is_d);
        let d = b_safe - 0x30u8;
        sc.status_acc = ct_select_u16(sc.status_acc, sc.status_acc + (d as u16), active);
    } else if i == 12 {
        pfx_match = ct_or1(ct_eq_u8(b, 0x20u8), ct_eq_u8(b, 0x0du8));
    }
    sc.status_ok = ct_and1(sc.status_ok, ct_select_u8(1u8, pfx_match, active));
}

struct HdrLineEvents {
    in_hdr: u8,
    st_line_done: u8,
    hdr_crlf_end: u8,
    hdr_line_end: u8,
    hdr_line_body: u8,
    line_cr_at_start: u8,
    line_normal: u8,
    is_cr: u8,
    b_low: u8,
}

#[inline(always)]
fn http_deframe_hdr_scan_flags(
    phase: u8,
    in_status_line: u8,
    at_line_start: u8,
    empty_line_cr: u8,
    prev_was_cr: u8,
    b: u8,
    active: u8,
) -> (ev: HdrLineEvents)
    requires
        in_status_line <= 1u8,
        at_line_start <= 1u8,
        empty_line_cr <= 1u8,
        prev_was_cr <= 1u8,
        active <= 1u8,
    ensures
        ev.in_hdr <= 1u8,
        ev.st_line_done <= 1u8,
        ev.hdr_crlf_end <= 1u8,
        ev.hdr_line_end <= 1u8,
        ev.hdr_line_body <= 1u8,
        ev.line_cr_at_start <= 1u8,
        ev.line_normal <= 1u8,
        ev.is_cr <= 1u8,
        ev.b_low == spec_ascii_to_lower(b),
        ev.is_cr == if b == 0x0du8 { 1u8 } else { 0u8 },
        ev.in_hdr == if active == 1u8 && phase == 0u8 { 1u8 } else { 0u8 },
        (ev.st_line_done == 1u8) <==> (ev.in_hdr == 1u8 && in_status_line == 1u8 && prev_was_cr == 1u8 && b == 0x0au8),
        (ev.hdr_crlf_end == 1u8) <==> (ev.in_hdr == 1u8 && in_status_line == 0u8 && empty_line_cr == 1u8 && prev_was_cr == 1u8 && b == 0x0au8),
        (ev.hdr_line_end == 1u8) <==> (ev.in_hdr == 1u8 && in_status_line == 0u8 && empty_line_cr == 0u8 && prev_was_cr == 1u8 && b == 0x0au8),
        (ev.hdr_line_body == 1u8) <==> (ev.in_hdr == 1u8 && in_status_line == 0u8 && !(prev_was_cr == 1u8 && b == 0x0au8)),
        (ev.line_cr_at_start == 1u8) <==> (ev.hdr_line_body == 1u8 && at_line_start == 1u8 && b == 0x0du8),
        (ev.line_normal == 1u8) <==> (ev.hdr_line_body == 1u8 && b != 0x0du8),
{
    let b_low = ct_ascii_to_lower(b);
    let is_cr = ct_eq_u8(b, 0x0du8);
    let is_lf = ct_eq_u8(b, 0x0au8);

    let in_hdr = ct_and1(active, ct_eq_u8(phase, 0u8));
    let in_st_line = ct_and1(in_hdr, in_status_line);
    let in_hdr_line = ct_and1(in_hdr, ct_not1(in_status_line));

    let cr_and_lf = ct_and1(prev_was_cr, is_lf);
    let st_line_done = ct_and1(in_st_line, cr_and_lf);
    let hdr_crlf_end = ct_and1(ct_and1(in_hdr_line, empty_line_cr), cr_and_lf);
    let hdr_line_end = ct_and1(ct_and1(in_hdr_line, ct_not1(empty_line_cr)), cr_and_lf);
    let hdr_line_body = ct_and1(in_hdr_line, ct_not1(cr_and_lf));

    let line_cr_at_start = ct_and1(ct_and1(hdr_line_body, at_line_start), is_cr);
    let line_normal = ct_and1(hdr_line_body, ct_not1(is_cr));
    HdrLineEvents {
        in_hdr,
        st_line_done,
        hdr_crlf_end,
        hdr_line_end,
        hdr_line_body,
        line_cr_at_start,
        line_normal,
        is_cr,
        b_low,
    }
}

struct HdrBodyCharNext {
    next_te_state: u8,
    next_cl_state: u8,
    next_te_cm: u8,
    next_te_line: u8,
    cl_good_d: u8,
    cl_bad_ch: u8,
    cl_enter_tws: u8,
    cl_next_val: usize,
}

#[inline(always)]
fn http_deframe_hdr_body_char_ct(
    cur_te: u8,
    cur_cl: u8,
    te_cm: u8,
    te_found_line: u8,
    cl_tmp: usize,
    cl_has_digit: u8,
    cl_trailing_ws: u8,
    b: u8,
    b_low: u8,
    line_normal: u8,
) -> (out: HdrBodyCharNext)
    requires
        cur_te <= 18u8 || cur_te == 255u8,
        cur_cl <= 15u8 || cur_cl == 255u8,
        te_cm <= 8u8,
        te_found_line <= 1u8,
        cl_tmp <= 0x3fff_ffffusize,
        cl_has_digit <= 1u8,
        cl_trailing_ws <= 1u8,
        line_normal <= 1u8,
    ensures
        out.next_te_state <= 18u8 || out.next_te_state == 255u8,
        out.next_cl_state <= 15u8 || out.next_cl_state == 255u8,
        out.next_te_cm <= 8u8,
        out.next_te_line <= 1u8,
        out.cl_good_d <= 1u8,
        out.cl_bad_ch <= 1u8,
        out.cl_enter_tws <= 1u8,
        out.cl_next_val <= 0x3fff_ffffusize,
        ({
            let te_is_val = cur_te == 18u8;
            let cl_is_val = cur_cl == 15u8;
            let s_te = if te_is_val { cur_te } else { spec_step_prefix_18(cur_te, b_low) };
            let s_cl = if cl_is_val { cur_cl } else { spec_step_prefix_15(cur_cl, b_low) };
            let s_cm = if te_is_val && line_normal == 1u8 { spec_step_chunked_word(te_cm, b_low) } else { te_cm };
            let s_tl = if te_is_val && line_normal == 1u8 { s_cm == 7u8 } else { te_found_line == 1u8 };
            let is_ows = b == 0x20u8 || b == 0x09u8;
            let is_dec = 0x30u8 <= b && b <= 0x39u8;
            let cl_can_mul = cl_tmp < 0x0666_6666usize;
            let g_d = is_dec && cl_trailing_ws == 0u8 && cl_can_mul;
            let b_ch = !is_ows && !g_d;
            let enter_tws = is_ows && cl_has_digit == 1u8;
            let d_val: usize = if is_dec { (b - 0x30u8) as usize } else { 0usize };
            &&& out.next_te_state == s_te
            &&& out.next_cl_state == s_cl
            &&& out.next_te_cm == s_cm
            &&& (out.next_te_line == 1u8) == s_tl
            &&& (out.cl_good_d == 1u8) == g_d
            &&& (out.cl_bad_ch == 1u8) == b_ch
            &&& (out.cl_enter_tws == 1u8) == enter_tws
            &&& (g_d ==> out.cl_next_val == (cl_tmp * 10 + d_val) as usize)
        }),
{
    let te_is_val = ct_eq_u8(cur_te, 18u8);
    let cl_is_val = ct_eq_u8(cur_cl, 15u8);
    let next_te_cand = ct_step_prefix_18(cur_te, b_low);
    let next_cl_cand = ct_step_prefix_15(cur_cl, b_low);
    let next_te_state = ct_select_u8(next_te_cand, cur_te, te_is_val);
    let next_cl_state = ct_select_u8(next_cl_cand, cur_cl, cl_is_val);
    let te_val_step = ct_and1(te_is_val, line_normal);
    let next_te_cm = ct_select_u8(te_cm, ct_step_chunked_word(te_cm, b_low), te_val_step);
    let next_te_line = ct_select_u8(te_found_line, ct_eq_u8(next_te_cm, 7u8), te_val_step);

    let is_ows = ct_or1(ct_eq_u8(b, 0x20u8), ct_eq_u8(b, 0x09u8));
    let is_dec = ct_in_range_u8(b, 0x30u8, 0x39u8);
    let cl_can_mul = ct_lt_usize(cl_tmp, 0x0666_6666usize);
    let cl_good_d = ct_and1(ct_and1(is_dec, ct_not1(cl_trailing_ws)), cl_can_mul);
    let cl_bad_ch = ct_and1(ct_not1(is_ows), ct_not1(cl_good_d));
    let cl_enter_tws = ct_and1(is_ows, cl_has_digit);
    let b_dec = ct_select_u8(0x30u8, b, is_dec);
    let d_val = b_dec - 0x30u8;
    let safe_cl = ct_select_usize(0, cl_tmp, cl_can_mul);
    let cl_next_val = ct_select_usize(cl_tmp, safe_cl * 10 + (d_val as usize), cl_can_mul);
    HdrBodyCharNext {
        next_te_state,
        next_cl_state,
        next_te_cm,
        next_te_line,
        cl_good_d,
        cl_bad_ch,
        cl_enter_tws,
        cl_next_val,
    }
}

struct HdrTeOut {
    te_state: u8,
    te_cm: u8,
    te_found_line: u8,
    first_te_done: u8,
    is_chunked: u8,
    te_bad: u8,
}

struct HdrClOut {
    cl_state: u8,
    first_cl_done: u8,
    has_cl: u8,
    cl_bad: u8,
    cl_tmp: usize,
    cl_has_digit: u8,
    cl_trailing_ws: u8,
    cl_line_bad: u8,
    content_length: usize,
}

#[inline(always)]
fn http_deframe_hdr_te_ct(
    te_state_in: u8,
    te_cm_in: u8,
    te_found_line_in: u8,
    first_te_done_in: u8,
    is_chunked_in: u8,
    te_bad_in: u8,
    st_line_done: u8,
    hdr_line_end: u8,
    line_normal: u8,
    next_te_state_body: u8,
    next_te_cm_body: u8,
    next_te_line_body: u8,
) -> (out: HdrTeOut)
    requires
        te_state_in <= 18u8 || te_state_in == 255u8,
        te_cm_in <= 8u8,
        te_found_line_in <= 1u8 && first_te_done_in <= 1u8 && is_chunked_in <= 1u8 && te_bad_in <= 1u8,
        st_line_done <= 1u8 && hdr_line_end <= 1u8 && line_normal <= 1u8,
        next_te_state_body <= 18u8 || next_te_state_body == 255u8,
        next_te_cm_body <= 8u8,
        next_te_line_body <= 1u8,
    ensures
        out.te_state <= 18u8 || out.te_state == 255u8,
        out.te_cm <= 8u8,
        out.te_found_line <= 1u8 && out.first_te_done <= 1u8 && out.is_chunked <= 1u8 && out.te_bad <= 1u8,
        ({
            let te_is_val = te_state_in == 18u8;
            let reset_hdr_line = st_line_done == 1u8 || hdr_line_end == 1u8;
            let commit_te = hdr_line_end == 1u8 && first_te_done_in == 0u8 && te_is_val;
            let dup_te = hdr_line_end == 1u8 && first_te_done_in == 1u8 && te_is_val;
            &&& out.first_te_done == if first_te_done_in == 1u8 || commit_te { 1u8 } else { 0u8 }
            &&& out.is_chunked == if is_chunked_in == 1u8 || (commit_te && te_found_line_in == 1u8) { 1u8 } else { 0u8 }
            &&& out.te_bad == if te_bad_in == 1u8 || (commit_te && te_found_line_in == 0u8) || dup_te { 1u8 } else { 0u8 }
            &&& out.te_state == if reset_hdr_line { 0u8 } else if line_normal == 1u8 { next_te_state_body } else { te_state_in }
            &&& out.te_cm == if reset_hdr_line { 0u8 } else { next_te_cm_body }
            &&& out.te_found_line == if reset_hdr_line { 0u8 } else { next_te_line_body }
        }),
{
    let _ = te_cm_in;
    let te_is_val = ct_eq_u8(te_state_in, 18u8);
    let commit_te = ct_and1(ct_and1(hdr_line_end, ct_not1(first_te_done_in)), te_is_val);
    let dup_te = ct_and1(ct_and1(hdr_line_end, first_te_done_in), te_is_val);
    let first_te_done = ct_or1(first_te_done_in, commit_te);
    let is_chunked = ct_or1(is_chunked_in, ct_and1(commit_te, te_found_line_in));
    let te_bad = ct_or1(te_bad_in, ct_or1(ct_and1(commit_te, ct_not1(te_found_line_in)), dup_te));
    let reset_hdr_line = ct_or1(st_line_done, hdr_line_end);
    let te_state_mid = ct_select_u8(te_state_in, next_te_state_body, line_normal);
    HdrTeOut {
        te_state: ct_select_u8(te_state_mid, 0u8, reset_hdr_line),
        te_cm: ct_select_u8(next_te_cm_body, 0u8, reset_hdr_line),
        te_found_line: ct_select_u8(next_te_line_body, 0u8, reset_hdr_line),
        first_te_done,
        is_chunked,
        te_bad,
    }
}

#[inline(always)]
fn http_deframe_hdr_cl_ct(
    cl_state_in: u8,
    first_cl_done_in: u8,
    has_cl_in: u8,
    cl_bad_in: u8,
    cl_tmp_in: usize,
    cl_has_digit_in: u8,
    cl_trailing_ws_in: u8,
    cl_line_bad_in: u8,
    content_length_in: usize,
    st_line_done: u8,
    hdr_line_end: u8,
    line_normal: u8,
    next_cl_state_body: u8,
    cl_good_d: u8,
    cl_bad_ch: u8,
    cl_enter_tws: u8,
    cl_next_val: usize,
) -> (out: HdrClOut)
    requires
        cl_state_in <= 15u8 || cl_state_in == 255u8,
        first_cl_done_in <= 1u8 && has_cl_in <= 1u8 && cl_bad_in <= 1u8,
        cl_tmp_in <= 0x3fff_ffffusize,
        cl_has_digit_in <= 1u8 && cl_trailing_ws_in <= 1u8 && cl_line_bad_in <= 1u8,
        content_length_in <= 0x3fff_ffffusize,
        st_line_done <= 1u8 && hdr_line_end <= 1u8 && line_normal <= 1u8,
        next_cl_state_body <= 15u8 || next_cl_state_body == 255u8,
        cl_good_d <= 1u8 && cl_bad_ch <= 1u8 && cl_enter_tws <= 1u8,
        cl_next_val <= 0x3fff_ffffusize,
    ensures
        out.cl_state <= 15u8 || out.cl_state == 255u8,
        out.first_cl_done <= 1u8 && out.has_cl <= 1u8 && out.cl_bad <= 1u8,
        out.cl_tmp <= 0x3fff_ffffusize,
        out.cl_has_digit <= 1u8 && out.cl_trailing_ws <= 1u8 && out.cl_line_bad <= 1u8,
        out.content_length <= 0x3fff_ffffusize,
        ({
            let cl_is_val = cl_state_in == 15u8;
            let reset_hdr_line = st_line_done == 1u8 || hdr_line_end == 1u8;
            let commit_cl = hdr_line_end == 1u8 && first_cl_done_in == 0u8 && cl_is_val;
            let dup_cl = hdr_line_end == 1u8 && first_cl_done_in == 1u8 && cl_is_val;
            let cl_valid_here = cl_line_bad_in == 0u8 && cl_has_digit_in == 1u8;
            &&& out.first_cl_done == if first_cl_done_in == 1u8 || commit_cl { 1u8 } else { 0u8 }
            &&& out.has_cl == if has_cl_in == 1u8 || (commit_cl && cl_valid_here) { 1u8 } else { 0u8 }
            &&& out.cl_bad == if cl_bad_in == 1u8 || (commit_cl && !cl_valid_here) || dup_cl { 1u8 } else { 0u8 }
            &&& out.content_length == if commit_cl && cl_valid_here { cl_tmp_in } else { content_length_in }
            &&& out.cl_state == if reset_hdr_line { 0u8 } else if line_normal == 1u8 { next_cl_state_body } else { cl_state_in }
            &&& out.cl_tmp == if reset_hdr_line { 0usize } else if line_normal == 1u8 && cl_is_val && cl_good_d == 1u8 { cl_next_val } else { cl_tmp_in }
            &&& out.cl_has_digit == if reset_hdr_line { 0u8 } else if cl_has_digit_in == 1u8 || (line_normal == 1u8 && cl_is_val && cl_good_d == 1u8) { 1u8 } else { 0u8 }
            &&& out.cl_trailing_ws == if reset_hdr_line { 0u8 } else if cl_trailing_ws_in == 1u8 || (line_normal == 1u8 && cl_is_val && cl_enter_tws == 1u8) { 1u8 } else { 0u8 }
            &&& out.cl_line_bad == if reset_hdr_line { 0u8 } else if cl_line_bad_in == 1u8 || (line_normal == 1u8 && cl_is_val && cl_bad_ch == 1u8) { 1u8 } else { 0u8 }
        }),
{
    let cl_is_val = ct_eq_u8(cl_state_in, 15u8);
    let do_cl_step = ct_and1(cl_is_val, line_normal);
    let commit_cl = ct_and1(ct_and1(hdr_line_end, ct_not1(first_cl_done_in)), cl_is_val);
    let dup_cl = ct_and1(ct_and1(hdr_line_end, first_cl_done_in), cl_is_val);
    let cl_valid_here = ct_and1(ct_not1(cl_line_bad_in), cl_has_digit_in);
    let first_cl_done = ct_or1(first_cl_done_in, commit_cl);
    let has_cl = ct_or1(has_cl_in, ct_and1(commit_cl, cl_valid_here));
    let cl_bad = ct_or1(cl_bad_in, ct_or1(ct_and1(commit_cl, ct_not1(cl_valid_here)), dup_cl));
    let content_length = ct_select_usize(content_length_in, cl_tmp_in, ct_and1(commit_cl, cl_valid_here));

    let reset_hdr_line = ct_or1(st_line_done, hdr_line_end);
    let cl_state_mid = ct_select_u8(cl_state_in, next_cl_state_body, line_normal);
    let cl_tmp_mid = ct_select_usize(cl_tmp_in, cl_next_val, ct_and1(do_cl_step, cl_good_d));
    let cl_has_digit_mid = ct_or1(cl_has_digit_in, ct_and1(do_cl_step, cl_good_d));
    let cl_trailing_ws_mid = ct_or1(cl_trailing_ws_in, ct_and1(do_cl_step, cl_enter_tws));
    let cl_line_bad_mid = ct_or1(cl_line_bad_in, ct_and1(do_cl_step, cl_bad_ch));

    HdrClOut {
        cl_state: ct_select_u8(cl_state_mid, 0u8, reset_hdr_line),
        first_cl_done,
        has_cl,
        cl_bad,
        cl_tmp: ct_select_usize(cl_tmp_mid, 0usize, reset_hdr_line),
        cl_has_digit: ct_select_u8(cl_has_digit_mid, 0u8, reset_hdr_line),
        cl_trailing_ws: ct_select_u8(cl_trailing_ws_mid, 0u8, reset_hdr_line),
        cl_line_bad: ct_select_u8(cl_line_bad_mid, 0u8, reset_hdr_line),
        content_length,
    }
}

struct HdrLinesEndOut {
    in_status_line: u8,
    empty_line_cr: u8,
    at_line_start: u8,
    prev_was_cr: u8,
    found_hdr: u8,
    hdr_end: usize,
    missing_framing: u8,
    hdr_next_phase: u8,
}

#[verifier::rlimit(25)]
#[inline(always)]
fn http_deframe_hdr_lines_end_ct(
    status_ok: u8,
    status_acc: u16,
    in_status_line_in: u8,
    empty_line_cr_in: u8,
    at_line_start_in: u8,
    prev_was_cr_in: u8,
    found_hdr_in: u8,
    hdr_end_in: usize,
    first_te_done: u8,
    is_chunked: u8,
    first_cl_done: u8,
    has_cl: u8,
    cl_bad: u8,
    te_bad: u8,
    missing_framing_in: u8,
    i: usize,
    head_flag: u8,
    fl: &HdrLineEvents,
) -> (out: HdrLinesEndOut)
    requires
        status_ok <= 1u8 && status_acc <= 999u16,
        in_status_line_in <= 1u8 && empty_line_cr_in <= 1u8 && at_line_start_in <= 1u8 && prev_was_cr_in <= 1u8,
        found_hdr_in <= 1u8 && hdr_end_in <= MAX_HTTP_RESP_LEN && missing_framing_in <= 1u8,
        first_te_done <= 1u8 && is_chunked <= 1u8 && first_cl_done <= 1u8 && has_cl <= 1u8 && cl_bad <= 1u8 && te_bad <= 1u8,
        i < MAX_HTTP_RESP_LEN,
        head_flag <= 1u8,
        fl.in_hdr <= 1u8 && fl.st_line_done <= 1u8 && fl.hdr_crlf_end <= 1u8
            && fl.hdr_line_end <= 1u8 && fl.hdr_line_body <= 1u8 && fl.line_cr_at_start <= 1u8
            && fl.is_cr <= 1u8,
    ensures
        out.in_status_line <= 1u8 && out.empty_line_cr <= 1u8 && out.at_line_start <= 1u8 && out.prev_was_cr <= 1u8,
        out.found_hdr <= 1u8 && out.hdr_end <= MAX_HTTP_RESP_LEN && out.missing_framing <= 1u8,
        1u8 <= out.hdr_next_phase && out.hdr_next_phase <= 13u8,
        ({
            let reset_hdr_line = fl.st_line_done == 1u8 || fl.hdr_line_end == 1u8;
            let hdr_status_ge_200 = status_ok == 1u8 && status_acc >= 200u16;
            let hdr_nodata = head_flag == 1u8 || status_acc == 204u16 || status_acc == 304u16;
            let hdr_te_cl_conflict = first_te_done == 1u8 && first_cl_done == 1u8;
            let hdr_chunked_ok = is_chunked == 1u8 && te_bad == 0u8 && !hdr_te_cl_conflict;
            let hdr_raw_ok = has_cl == 1u8 && cl_bad == 0u8 && te_bad == 0u8 && first_te_done == 0u8;
            let p_expected: u8 = if !hdr_status_ge_200 {
                13u8
            } else if hdr_nodata {
                12u8
            } else if hdr_chunked_ok {
                1u8
            } else if hdr_raw_ok {
                11u8
            } else {
                13u8
            };
            let need_framing = fl.hdr_crlf_end == 1u8 && hdr_status_ge_200 && !hdr_nodata
                && is_chunked == 0u8 && has_cl == 0u8 && te_bad == 0u8;
            &&& out.in_status_line == if fl.st_line_done == 1u8 { 0u8 } else { in_status_line_in }
            &&& out.empty_line_cr == if reset_hdr_line || fl.hdr_crlf_end == 1u8 { 0u8 } else if fl.hdr_line_body == 1u8 { fl.line_cr_at_start } else { empty_line_cr_in }
            &&& out.at_line_start == if reset_hdr_line { 1u8 } else if fl.hdr_line_body == 1u8 { 0u8 } else { at_line_start_in }
            &&& out.prev_was_cr == if reset_hdr_line || fl.hdr_crlf_end == 1u8 { 0u8 } else if fl.in_hdr == 1u8 { fl.is_cr } else { prev_was_cr_in }
            &&& out.found_hdr == if found_hdr_in == 1u8 || fl.hdr_crlf_end == 1u8 { 1u8 } else { 0u8 }
            &&& out.hdr_end == if fl.hdr_crlf_end == 1u8 { (i + 1) as usize } else { hdr_end_in }
            &&& out.missing_framing == if missing_framing_in == 1u8 || need_framing { 1u8 } else { 0u8 }
            &&& out.hdr_next_phase == p_expected
        }),
{
    let reset_hdr_line = ct_or1(fl.st_line_done, fl.hdr_line_end);
    let in_status_line = ct_select_u8(in_status_line_in, 0u8, fl.st_line_done);
    let empty_line_cr_mid = ct_select_u8(empty_line_cr_in, fl.line_cr_at_start, fl.hdr_line_body);
    let empty_line_cr = ct_select_u8(empty_line_cr_mid, 0u8, ct_or1(reset_hdr_line, fl.hdr_crlf_end));
    let at_line_start_mid = ct_select_u8(at_line_start_in, 0u8, fl.hdr_line_body);
    let at_line_start = ct_select_u8(at_line_start_mid, 1u8, reset_hdr_line);
    let prev_was_cr_mid = ct_select_u8(prev_was_cr_in, fl.is_cr, fl.in_hdr);
    let prev_was_cr = ct_select_u8(prev_was_cr_mid, 0u8, ct_or1(reset_hdr_line, fl.hdr_crlf_end));

    let found_hdr = ct_or1(found_hdr_in, fl.hdr_crlf_end);
    let hdr_end = ct_select_usize(hdr_end_in, i + 1, fl.hdr_crlf_end);
    let hdr_status_ge_200 = ct_and1(status_ok, ct_not1(ct_lt_u16(status_acc, 200u16)));
    let hdr_nodata = ct_or1(head_flag, ct_or1(ct_eq_u16(status_acc, 204u16), ct_eq_u16(status_acc, 304u16)));
    let hdr_te_cl_conflict = ct_and1(first_te_done, first_cl_done);
    let hdr_chunked_ok = ct_and1(ct_and1(is_chunked, ct_not1(te_bad)), ct_not1(hdr_te_cl_conflict));
    let hdr_raw_ok = ct_and1(ct_and1(has_cl, ct_not1(cl_bad)), ct_and1(ct_not1(te_bad), ct_not1(first_te_done)));
    let p_fail_or_raw = ct_select_u8(13u8, 11u8, hdr_raw_ok);
    let p_body_kind = ct_select_u8(p_fail_or_raw, 1u8, hdr_chunked_ok);
    let p_valid_st = ct_select_u8(p_body_kind, 12u8, hdr_nodata);
    let hdr_next_phase = ct_select_u8(13u8, p_valid_st, hdr_status_ge_200);
    let need_framing = ct_and1(
        ct_and1(fl.hdr_crlf_end, hdr_status_ge_200),
        ct_and1(ct_and1(ct_not1(hdr_nodata), ct_not1(is_chunked)), ct_and1(ct_not1(has_cl), ct_not1(te_bad))),
    );
    let missing_framing = ct_or1(missing_framing_in, need_framing);
    HdrLinesEndOut {
        in_status_line,
        empty_line_cr,
        at_line_start,
        prev_was_cr,
        found_hdr,
        hdr_end,
        missing_framing,
        hdr_next_phase,
    }
}

#[verifier::rlimit(20)]
proof fn lemma_prove_hdr_te(
    st_in: SpecHttpState,
    pos: int,
    b: u8,
    head_flag: u8,
    sc_in: HttpDeScalars,
    fl: HdrLineEvents,
    body_next: HdrBodyCharNext,
    te_out: HdrTeOut,
)
    requires
        sc_in.wf(),
        0 <= pos < MAX_HTTP_RESP_LEN,
        st_in.phase == sc_in.phase,
        (sc_in.in_status_line == 1u8) == st_in.in_status_line,
        (sc_in.empty_line_cr == 1u8) == st_in.empty_line_cr,
        (sc_in.prev_was_cr == 1u8) == st_in.prev_was_cr,
        sc_in.te_state == st_in.te_state && sc_in.te_cm == st_in.te_cm,
        (sc_in.te_found_line == 1u8) == st_in.te_found_line,
        (sc_in.first_te_done == 1u8) == st_in.first_te_done,
        (sc_in.is_chunked == 1u8) == st_in.is_chunked,
        (sc_in.te_bad == 1u8) == st_in.te_bad,
        fl.in_hdr <= 1u8 && fl.st_line_done <= 1u8 && fl.hdr_crlf_end <= 1u8
            && fl.hdr_line_end <= 1u8 && fl.line_normal <= 1u8,
        fl.in_hdr == if sc_in.phase == 0u8 { 1u8 } else { 0u8 },
        fl.b_low == spec_ascii_to_lower(b),
        (fl.st_line_done == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 1u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_crlf_end == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && sc_in.empty_line_cr == 1u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_line_end == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && sc_in.empty_line_cr == 0u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.line_normal == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && !(sc_in.prev_was_cr == 1u8 && b == 0x0au8) && b != 0x0du8),
        body_next.next_te_state == if sc_in.te_state == 18u8 { sc_in.te_state } else { spec_step_prefix_18(sc_in.te_state, fl.b_low) },
        body_next.next_te_cm == if sc_in.te_state == 18u8 && fl.line_normal == 1u8 { spec_step_chunked_word(sc_in.te_cm, fl.b_low) } else { sc_in.te_cm },
        (body_next.next_te_line == 1u8) == (if sc_in.te_state == 18u8 && fl.line_normal == 1u8 { body_next.next_te_cm == 7u8 } else { sc_in.te_found_line == 1u8 }),
        ({
            let te_is_val = sc_in.te_state == 18u8;
            let reset_hdr_line = fl.st_line_done == 1u8 || fl.hdr_line_end == 1u8;
            let commit_te = fl.hdr_line_end == 1u8 && sc_in.first_te_done == 0u8 && te_is_val;
            let dup_te = fl.hdr_line_end == 1u8 && sc_in.first_te_done == 1u8 && te_is_val;
            &&& te_out.first_te_done == if sc_in.first_te_done == 1u8 || commit_te { 1u8 } else { 0u8 }
            &&& te_out.is_chunked == if sc_in.is_chunked == 1u8 || (commit_te && sc_in.te_found_line == 1u8) { 1u8 } else { 0u8 }
            &&& te_out.te_bad == if sc_in.te_bad == 1u8 || (commit_te && sc_in.te_found_line == 0u8) || dup_te { 1u8 } else { 0u8 }
            &&& te_out.te_state == if reset_hdr_line { 0u8 } else if fl.line_normal == 1u8 { body_next.next_te_state } else { sc_in.te_state }
            &&& te_out.te_cm == if reset_hdr_line { 0u8 } else { body_next.next_te_cm }
            &&& te_out.te_found_line == if reset_hdr_line { 0u8 } else { body_next.next_te_line }
        }),
    ensures
        ({
            let (st_out, _, _) = spec_http_hdr_step(st_in, pos, b, head_flag == 1u8);
            &&& te_out.te_state == st_out.te_state
            &&& te_out.te_cm == st_out.te_cm
            &&& (te_out.te_found_line == 1u8) == st_out.te_found_line
            &&& (te_out.first_te_done == 1u8) == st_out.first_te_done
            &&& (te_out.is_chunked == 1u8) == st_out.is_chunked
            &&& (te_out.te_bad == 1u8) == st_out.te_bad
        }),
{
    reveal(spec_http_hdr_step);
    let (st_out, _, _) = spec_http_hdr_step(st_in, pos, b, head_flag == 1u8);
    if sc_in.phase != 0u8 {
        assert(te_out.te_state == st_out.te_state && te_out.te_cm == st_out.te_cm);
    } else if st_in.in_status_line {
        assert(fl.line_normal == 0u8 && fl.hdr_line_end == 0u8);
        assert(te_out.te_state == st_out.te_state && (te_out.te_found_line == 1u8) == st_out.te_found_line);
    } else if st_in.empty_line_cr && st_in.prev_was_cr && b == 0x0au8 {
        assert(fl.hdr_line_end == 0u8 && fl.st_line_done == 0u8 && fl.line_normal == 0u8);
        assert(te_out.te_state == st_out.te_state && (te_out.is_chunked == 1u8) == st_out.is_chunked);
    } else if st_in.prev_was_cr && b == 0x0au8 {
        assert(fl.hdr_line_end == 1u8);
        assert((te_out.first_te_done == 1u8) == st_out.first_te_done && (te_out.is_chunked == 1u8) == st_out.is_chunked);
    } else if st_in.at_line_start && b == 0x0du8 {
        assert(fl.st_line_done == 0u8 && fl.hdr_line_end == 0u8 && fl.line_normal == 0u8);
        assert(te_out.te_state == st_out.te_state);
    } else if b == 0x0du8 {
        assert(fl.st_line_done == 0u8 && fl.hdr_line_end == 0u8 && fl.line_normal == 0u8);
        assert(te_out.te_state == st_out.te_state);
    } else {
        assert(fl.line_normal == 1u8 && fl.st_line_done == 0u8 && fl.hdr_line_end == 0u8);
        assert(te_out.te_state == st_out.te_state && te_out.te_cm == st_out.te_cm);
    }
}

#[verifier::rlimit(20)]
proof fn lemma_prove_hdr_cl(
    st_in: SpecHttpState,
    pos: int,
    b: u8,
    head_flag: u8,
    sc_in: HttpDeScalars,
    fl: HdrLineEvents,
    body_next: HdrBodyCharNext,
    cl_out: HdrClOut,
)
    requires
        sc_in.wf(),
        0 <= pos < MAX_HTTP_RESP_LEN,
        st_in.phase == sc_in.phase,
        (sc_in.in_status_line == 1u8) == st_in.in_status_line,
        (sc_in.empty_line_cr == 1u8) == st_in.empty_line_cr,
        (sc_in.prev_was_cr == 1u8) == st_in.prev_was_cr,
        sc_in.cl_state == st_in.cl_state,
        (sc_in.first_cl_done == 1u8) == st_in.first_cl_done && (sc_in.has_cl == 1u8) == st_in.has_cl && (sc_in.cl_bad == 1u8) == st_in.cl_bad,
        sc_in.cl_tmp == st_in.cl_tmp && (sc_in.cl_has_digit == 1u8) == st_in.cl_has_digit && (sc_in.cl_trailing_ws == 1u8) == st_in.cl_trailing_ws && (sc_in.cl_line_bad == 1u8) == st_in.cl_line_bad,
        sc_in.content_length == st_in.content_length,
        fl.in_hdr <= 1u8 && fl.st_line_done <= 1u8 && fl.hdr_crlf_end <= 1u8
            && fl.hdr_line_end <= 1u8 && fl.line_normal <= 1u8,
        fl.in_hdr == if sc_in.phase == 0u8 { 1u8 } else { 0u8 },
        fl.b_low == spec_ascii_to_lower(b),
        (fl.st_line_done == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 1u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_crlf_end == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && sc_in.empty_line_cr == 1u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_line_end == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && sc_in.empty_line_cr == 0u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.line_normal == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && !(sc_in.prev_was_cr == 1u8 && b == 0x0au8) && b != 0x0du8),
        ({
            let cl_is_val = sc_in.cl_state == 15u8;
            let is_ows = b == 0x20u8 || b == 0x09u8;
            let is_dec = 0x30u8 <= b && b <= 0x39u8;
            let cl_can_mul = sc_in.cl_tmp < 0x0666_6666usize;
            let g_d = is_dec && sc_in.cl_trailing_ws == 0u8 && cl_can_mul;
            let b_ch = !is_ows && !g_d;
            let enter_tws = is_ows && sc_in.cl_has_digit == 1u8;
            let d_val: usize = if is_dec { (b - 0x30u8) as usize } else { 0usize };
            &&& body_next.next_cl_state == if cl_is_val { sc_in.cl_state } else { spec_step_prefix_15(sc_in.cl_state, fl.b_low) }
            &&& (body_next.cl_good_d == 1u8) == g_d
            &&& (body_next.cl_bad_ch == 1u8) == b_ch
            &&& (body_next.cl_enter_tws == 1u8) == enter_tws
            &&& (g_d ==> body_next.cl_next_val == (sc_in.cl_tmp * 10 + d_val) as usize)
        }),
        ({
            let cl_is_val = sc_in.cl_state == 15u8;
            let reset_hdr_line = fl.st_line_done == 1u8 || fl.hdr_line_end == 1u8;
            let commit_cl = fl.hdr_line_end == 1u8 && sc_in.first_cl_done == 0u8 && cl_is_val;
            let dup_cl = fl.hdr_line_end == 1u8 && sc_in.first_cl_done == 1u8 && cl_is_val;
            let cl_valid_here = sc_in.cl_line_bad == 0u8 && sc_in.cl_has_digit == 1u8;
            &&& cl_out.first_cl_done == if sc_in.first_cl_done == 1u8 || commit_cl { 1u8 } else { 0u8 }
            &&& cl_out.has_cl == if sc_in.has_cl == 1u8 || (commit_cl && cl_valid_here) { 1u8 } else { 0u8 }
            &&& cl_out.cl_bad == if sc_in.cl_bad == 1u8 || (commit_cl && !cl_valid_here) || dup_cl { 1u8 } else { 0u8 }
            &&& cl_out.content_length == if commit_cl && cl_valid_here { sc_in.cl_tmp } else { sc_in.content_length }
            &&& cl_out.cl_state == if reset_hdr_line { 0u8 } else if fl.line_normal == 1u8 { body_next.next_cl_state } else { sc_in.cl_state }
            &&& cl_out.cl_tmp == if reset_hdr_line { 0usize } else if fl.line_normal == 1u8 && cl_is_val && body_next.cl_good_d == 1u8 { body_next.cl_next_val } else { sc_in.cl_tmp }
            &&& cl_out.cl_has_digit == if reset_hdr_line { 0u8 } else if sc_in.cl_has_digit == 1u8 || (fl.line_normal == 1u8 && cl_is_val && body_next.cl_good_d == 1u8) { 1u8 } else { 0u8 }
            &&& cl_out.cl_trailing_ws == if reset_hdr_line { 0u8 } else if sc_in.cl_trailing_ws == 1u8 || (fl.line_normal == 1u8 && cl_is_val && body_next.cl_enter_tws == 1u8) { 1u8 } else { 0u8 }
            &&& cl_out.cl_line_bad == if reset_hdr_line { 0u8 } else if sc_in.cl_line_bad == 1u8 || (fl.line_normal == 1u8 && cl_is_val && body_next.cl_bad_ch == 1u8) { 1u8 } else { 0u8 }
        }),
    ensures
        ({
            let (st_out, _, _) = spec_http_hdr_step(st_in, pos, b, head_flag == 1u8);
            &&& cl_out.cl_state == st_out.cl_state
            &&& (cl_out.first_cl_done == 1u8) == st_out.first_cl_done
            &&& (cl_out.has_cl == 1u8) == st_out.has_cl
            &&& (cl_out.cl_bad == 1u8) == st_out.cl_bad
            &&& cl_out.cl_tmp == st_out.cl_tmp
            &&& (cl_out.cl_has_digit == 1u8) == st_out.cl_has_digit
            &&& (cl_out.cl_trailing_ws == 1u8) == st_out.cl_trailing_ws
            &&& (cl_out.cl_line_bad == 1u8) == st_out.cl_line_bad
            &&& cl_out.content_length == st_out.content_length
        }),
{
    reveal(spec_http_hdr_step);
    let (st_out, _, _) = spec_http_hdr_step(st_in, pos, b, head_flag == 1u8);
    if sc_in.phase != 0u8 {
        assert(cl_out.cl_state == st_out.cl_state && cl_out.content_length == st_out.content_length);
    } else if st_in.in_status_line {
        assert(fl.line_normal == 0u8 && fl.hdr_line_end == 0u8);
        assert(cl_out.cl_state == st_out.cl_state && cl_out.cl_tmp == st_out.cl_tmp);
    } else if st_in.empty_line_cr && st_in.prev_was_cr && b == 0x0au8 {
        assert(fl.hdr_line_end == 0u8 && fl.st_line_done == 0u8 && fl.line_normal == 0u8);
        assert(cl_out.cl_state == st_out.cl_state && cl_out.content_length == st_out.content_length);
    } else if st_in.prev_was_cr && b == 0x0au8 {
        assert(fl.hdr_line_end == 1u8);
        assert((cl_out.first_cl_done == 1u8) == st_out.first_cl_done && (cl_out.has_cl == 1u8) == st_out.has_cl && cl_out.content_length == st_out.content_length);
    } else if st_in.at_line_start && b == 0x0du8 {
        assert(fl.st_line_done == 0u8 && fl.hdr_line_end == 0u8 && fl.line_normal == 0u8);
        assert(cl_out.cl_state == st_out.cl_state && cl_out.cl_tmp == st_out.cl_tmp);
    } else if b == 0x0du8 {
        assert(fl.st_line_done == 0u8 && fl.hdr_line_end == 0u8 && fl.line_normal == 0u8);
        assert(cl_out.cl_state == st_out.cl_state && cl_out.cl_tmp == st_out.cl_tmp);
    } else {
        assert(fl.line_normal == 1u8 && fl.st_line_done == 0u8 && fl.hdr_line_end == 0u8);
        assert(cl_out.cl_state == st_out.cl_state && cl_out.cl_tmp == st_out.cl_tmp);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn lemma_prove_hdr_lines_end(
    st_in: SpecHttpState,
    pos: int,
    b: u8,
    head_flag: u8,
    sc_in: HttpDeScalars,
    te_first_te_done: u8,
    te_is_chunked: u8,
    cl_first_cl_done: u8,
    cl_has_cl: u8,
    cl_bad: u8,
    te_bad: u8,
    fl: HdrLineEvents,
    le_out: HdrLinesEndOut,
)
    requires
        sc_in.wf(),
        0 <= pos < MAX_HTTP_RESP_LEN,
        head_flag <= 1u8,
        te_first_te_done <= 1u8 && te_is_chunked <= 1u8 && cl_first_cl_done <= 1u8 && cl_has_cl <= 1u8 && cl_bad <= 1u8 && te_bad <= 1u8,
        fl.in_hdr <= 1u8 && fl.st_line_done <= 1u8 && fl.hdr_crlf_end <= 1u8
            && fl.hdr_line_end <= 1u8 && fl.hdr_line_body <= 1u8 && fl.line_cr_at_start <= 1u8
            && fl.line_normal <= 1u8 && fl.is_cr <= 1u8,
        fl.in_hdr == if sc_in.phase == 0u8 { 1u8 } else { 0u8 },
        (fl.st_line_done == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 1u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_crlf_end == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && sc_in.empty_line_cr == 1u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_line_end == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && sc_in.empty_line_cr == 0u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_line_body == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && !(sc_in.prev_was_cr == 1u8 && b == 0x0au8)),
        (fl.line_cr_at_start == 1u8) <==> (fl.hdr_line_body == 1u8 && sc_in.at_line_start == 1u8 && b == 0x0du8),
        fl.is_cr == if b == 0x0du8 { 1u8 } else { 0u8 },
        st_in.phase == sc_in.phase,
        (sc_in.status_ok == 1u8) == st_in.status_ok,
        sc_in.status_acc == st_in.status_acc,
        (sc_in.in_status_line == 1u8) == st_in.in_status_line,
        (sc_in.at_line_start == 1u8) == st_in.at_line_start,
        (sc_in.empty_line_cr == 1u8) == st_in.empty_line_cr,
        (sc_in.prev_was_cr == 1u8) == st_in.prev_was_cr,
        (sc_in.found_hdr == 1u8) == st_in.found_hdr,
        sc_in.hdr_end == st_in.hdr_end,
        (sc_in.missing_framing == 1u8) == st_in.missing_framing,
        fl.hdr_crlf_end == 1u8 ==> (
            (te_first_te_done == 1u8) == st_in.first_te_done
            && (te_is_chunked == 1u8) == st_in.is_chunked
            && (te_bad == 1u8) == st_in.te_bad
            && (cl_first_cl_done == 1u8) == st_in.first_cl_done
            && (cl_has_cl == 1u8) == st_in.has_cl
            && (cl_bad == 1u8) == st_in.cl_bad
        ),
        ({
            let reset_hdr_line = fl.st_line_done == 1u8 || fl.hdr_line_end == 1u8;
            let hdr_status_ge_200 = sc_in.status_ok == 1u8 && sc_in.status_acc >= 200u16;
            let hdr_nodata = head_flag == 1u8 || sc_in.status_acc == 204u16 || sc_in.status_acc == 304u16;
            let hdr_te_cl_conflict = te_first_te_done == 1u8 && cl_first_cl_done == 1u8;
            let hdr_chunked_ok = te_is_chunked == 1u8 && te_bad == 0u8 && !hdr_te_cl_conflict;
            let hdr_raw_ok = cl_has_cl == 1u8 && cl_bad == 0u8 && te_bad == 0u8 && te_first_te_done == 0u8;
            let p_expected: u8 = if !hdr_status_ge_200 { 13u8 } else if hdr_nodata { 12u8 } else if hdr_chunked_ok { 1u8 } else if hdr_raw_ok { 11u8 } else { 13u8 };
            let need_framing = fl.hdr_crlf_end == 1u8 && hdr_status_ge_200 && !hdr_nodata
                && te_is_chunked == 0u8 && cl_has_cl == 0u8 && te_bad == 0u8;
            &&& le_out.in_status_line == if fl.st_line_done == 1u8 { 0u8 } else { sc_in.in_status_line }
            &&& le_out.empty_line_cr == if reset_hdr_line || fl.hdr_crlf_end == 1u8 { 0u8 } else if fl.hdr_line_body == 1u8 { fl.line_cr_at_start } else { sc_in.empty_line_cr }
            &&& le_out.at_line_start == if reset_hdr_line { 1u8 } else if fl.hdr_line_body == 1u8 { 0u8 } else { sc_in.at_line_start }
            &&& le_out.prev_was_cr == if reset_hdr_line || fl.hdr_crlf_end == 1u8 { 0u8 } else if fl.in_hdr == 1u8 { fl.is_cr } else { sc_in.prev_was_cr }
            &&& le_out.found_hdr == if sc_in.found_hdr == 1u8 || fl.hdr_crlf_end == 1u8 { 1u8 } else { 0u8 }
            &&& le_out.hdr_end == if fl.hdr_crlf_end == 1u8 { (pos + 1) as usize } else { sc_in.hdr_end }
            &&& le_out.missing_framing == if sc_in.missing_framing == 1u8 || need_framing { 1u8 } else { 0u8 }
            &&& le_out.hdr_next_phase == p_expected
        }),
    ensures
        ({
            let (st_out, end_ev, next_p) = spec_http_hdr_step(
                st_in, pos, b, head_flag == 1u8
            );
            &&& (fl.hdr_crlf_end == 1u8) == end_ev
            &&& (end_ev ==> le_out.hdr_next_phase == next_p)
            &&& (le_out.in_status_line == 1u8) == st_out.in_status_line
            &&& (le_out.at_line_start == 1u8) == st_out.at_line_start
            &&& (le_out.empty_line_cr == 1u8) == st_out.empty_line_cr
            &&& (le_out.prev_was_cr == 1u8) == st_out.prev_was_cr
            &&& (le_out.found_hdr == 1u8) == st_out.found_hdr
            &&& le_out.hdr_end == st_out.hdr_end
            &&& (le_out.missing_framing == 1u8) == st_out.missing_framing
        }),
{
    reveal(spec_http_hdr_step);
}

proof fn lemma_hdr_step_preserves_other_fields(
    st_in: SpecHttpState,
    pos: int,
    b: u8,
    is_head_req: bool,
)
    ensures
        ({
            let (st_out, _, _) = spec_http_hdr_step(st_in, pos, b, is_head_req);
            &&& st_out.phase == st_in.phase
            &&& st_out.status_ok == st_in.status_ok
            &&& st_out.status_acc == st_in.status_acc
            &&& st_out.cur_chunk_len == st_in.cur_chunk_len
            &&& st_out.hex_nonempty == st_in.hex_nonempty
            &&& st_out.chunk_rem == st_in.chunk_rem
            &&& st_out.chunk_count == st_in.chunk_count
            &&& st_out.chunk_offs == st_in.chunk_offs
            &&& st_out.chunk_lens == st_in.chunk_lens
            &&& st_out.body_total_len == st_in.body_total_len
            &&& st_out.chunk_err == st_in.chunk_err
            &&& st_out.too_many_chunks == st_in.too_many_chunks
            &&& st_out.chunk_done == st_in.chunk_done
        }),
{
    reveal(spec_http_hdr_step);
}

proof fn lemma_unpack_hdr_in_matches(
    sc: HttpDeScalars,
    st: SpecHttpState,
    offs: Seq<usize>,
    lens: Seq<usize>,
)
    requires
        sc.matches_state(st, offs, lens),
    ensures
        sc.phase == st.phase,
        (sc.status_ok == 1u8) == st.status_ok,
        sc.status_acc == st.status_acc,
        (sc.in_status_line == 1u8) == st.in_status_line,
        (sc.at_line_start == 1u8) == st.at_line_start,
        (sc.empty_line_cr == 1u8) == st.empty_line_cr,
        (sc.prev_was_cr == 1u8) == st.prev_was_cr,
        (sc.found_hdr == 1u8) == st.found_hdr,
        sc.hdr_end == st.hdr_end,
        sc.te_state == st.te_state && sc.cl_state == st.cl_state && sc.te_cm == st.te_cm,
        (sc.te_found_line == 1u8) == st.te_found_line,
        (sc.first_te_done == 1u8) == st.first_te_done,
        (sc.is_chunked == 1u8) == st.is_chunked,
        (sc.te_bad == 1u8) == st.te_bad,
        (sc.first_cl_done == 1u8) == st.first_cl_done,
        (sc.has_cl == 1u8) == st.has_cl,
        (sc.cl_bad == 1u8) == st.cl_bad,
        sc.cl_tmp == st.cl_tmp,
        (sc.cl_has_digit == 1u8) == st.cl_has_digit,
        (sc.cl_trailing_ws == 1u8) == st.cl_trailing_ws,
        (sc.cl_line_bad == 1u8) == st.cl_line_bad,
        sc.content_length == st.content_length,
        (sc.missing_framing == 1u8) == st.missing_framing,
{
    reveal(HttpDeScalars::matches_state);
}

proof fn lemma_pack_hdr_out_matches(
    sc_in: HttpDeScalars,
    sc_out: HttpDeScalars,
    st_in: SpecHttpState,
    st_out: SpecHttpState,
    offs: Seq<usize>,
    lens: Seq<usize>,
    status_ok1: bool,
    status_acc1: u16,
    te_out: HdrTeOut,
    cl_out: HdrClOut,
    le_out: HdrLinesEndOut,
)
    requires
        sc_in.matches_state(st_in, offs, lens),
        sc_out == (HttpDeScalars {
            in_status_line: le_out.in_status_line,
            at_line_start: le_out.at_line_start,
            empty_line_cr: le_out.empty_line_cr,
            prev_was_cr: le_out.prev_was_cr,
            found_hdr: le_out.found_hdr,
            hdr_end: le_out.hdr_end,
            te_state: te_out.te_state,
            cl_state: cl_out.cl_state,
            te_cm: te_out.te_cm,
            te_found_line: te_out.te_found_line,
            first_te_done: te_out.first_te_done,
            is_chunked: te_out.is_chunked,
            te_bad: te_out.te_bad,
            first_cl_done: cl_out.first_cl_done,
            has_cl: cl_out.has_cl,
            cl_bad: cl_out.cl_bad,
            cl_tmp: cl_out.cl_tmp,
            cl_has_digit: cl_out.cl_has_digit,
            cl_trailing_ws: cl_out.cl_trailing_ws,
            cl_line_bad: cl_out.cl_line_bad,
            content_length: cl_out.content_length,
            missing_framing: le_out.missing_framing,
            ..sc_in
        }),
        st_out.phase == st_in.phase,
        st_out.status_ok == status_ok1 && (sc_in.status_ok == 1u8) == status_ok1,
        st_out.status_acc == status_acc1 && sc_in.status_acc == status_acc1,
        st_out.cur_chunk_len == st_in.cur_chunk_len,
        st_out.hex_nonempty == st_in.hex_nonempty,
        st_out.chunk_rem == st_in.chunk_rem,
        st_out.chunk_count == st_in.chunk_count,
        st_out.chunk_offs == st_in.chunk_offs,
        st_out.chunk_lens == st_in.chunk_lens,
        st_out.body_total_len == st_in.body_total_len,
        st_out.chunk_err == st_in.chunk_err,
        st_out.too_many_chunks == st_in.too_many_chunks,
        st_out.chunk_done == st_in.chunk_done,
        te_out.te_state == st_out.te_state && te_out.te_cm == st_out.te_cm,
        (te_out.te_found_line == 1u8) == st_out.te_found_line,
        (te_out.first_te_done == 1u8) == st_out.first_te_done,
        (te_out.is_chunked == 1u8) == st_out.is_chunked,
        (te_out.te_bad == 1u8) == st_out.te_bad,
        cl_out.cl_state == st_out.cl_state,
        (cl_out.first_cl_done == 1u8) == st_out.first_cl_done,
        (cl_out.has_cl == 1u8) == st_out.has_cl,
        (cl_out.cl_bad == 1u8) == st_out.cl_bad,
        cl_out.cl_tmp == st_out.cl_tmp,
        (cl_out.cl_has_digit == 1u8) == st_out.cl_has_digit,
        (cl_out.cl_trailing_ws == 1u8) == st_out.cl_trailing_ws,
        (cl_out.cl_line_bad == 1u8) == st_out.cl_line_bad,
        cl_out.content_length == st_out.content_length,
        (le_out.in_status_line == 1u8) == st_out.in_status_line,
        (le_out.at_line_start == 1u8) == st_out.at_line_start,
        (le_out.empty_line_cr == 1u8) == st_out.empty_line_cr,
        (le_out.prev_was_cr == 1u8) == st_out.prev_was_cr,
        (le_out.found_hdr == 1u8) == st_out.found_hdr,
        le_out.hdr_end == st_out.hdr_end,
        (le_out.missing_framing == 1u8) == st_out.missing_framing,
    ensures
        sc_out.matches_state(st_out, offs, lens),
{
    reveal(HttpDeScalars::matches_state);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_prove_hdr_step_te_cl(
    sc_in: HttpDeScalars,
    offs: Seq<usize>,
    lens: Seq<usize>,
    st_in: SpecHttpState,
    pos: int,
    b: u8,
    head_flag: u8,
    fl: HdrLineEvents,
    body_next: HdrBodyCharNext,
    te_out: HdrTeOut,
    cl_out: HdrClOut,
)
    requires
        sc_in.wf(),
        0 <= pos < MAX_HTTP_RESP_LEN,
        head_flag <= 1u8,
        sc_in.matches_state(st_in, offs, lens),
        fl.in_hdr == if sc_in.phase == 0u8 { 1u8 } else { 0u8 },
        fl.st_line_done <= 1u8 && fl.hdr_crlf_end <= 1u8 && fl.hdr_line_end <= 1u8
            && fl.hdr_line_body <= 1u8 && fl.line_cr_at_start <= 1u8 && fl.line_normal <= 1u8
            && fl.is_cr <= 1u8,
        fl.b_low == spec_ascii_to_lower(b),
        (fl.st_line_done == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 1u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_crlf_end == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && sc_in.empty_line_cr == 1u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_line_end == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && sc_in.empty_line_cr == 0u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.line_normal == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && !(sc_in.prev_was_cr == 1u8 && b == 0x0au8) && b != 0x0du8),
        ({
            let te_is_val = sc_in.te_state == 18u8;
            let cl_is_val = sc_in.cl_state == 15u8;
            let s_te = if te_is_val { sc_in.te_state } else { spec_step_prefix_18(sc_in.te_state, fl.b_low) };
            let s_cl = if cl_is_val { sc_in.cl_state } else { spec_step_prefix_15(sc_in.cl_state, fl.b_low) };
            let s_cm = if te_is_val && fl.line_normal == 1u8 { spec_step_chunked_word(sc_in.te_cm, fl.b_low) } else { sc_in.te_cm };
            let s_tl = if te_is_val && fl.line_normal == 1u8 { s_cm == 7u8 } else { sc_in.te_found_line == 1u8 };
            let is_ows = b == 0x20u8 || b == 0x09u8;
            let is_dec = 0x30u8 <= b && b <= 0x39u8;
            let cl_can_mul = sc_in.cl_tmp < 0x0666_6666usize;
            let g_d = is_dec && sc_in.cl_trailing_ws == 0u8 && cl_can_mul;
            let b_ch = !is_ows && !g_d;
            let enter_tws = is_ows && sc_in.cl_has_digit == 1u8;
            let d_val: usize = if is_dec { (b - 0x30u8) as usize } else { 0usize };
            &&& body_next.next_te_state == s_te
            &&& body_next.next_cl_state == s_cl
            &&& body_next.next_te_cm == s_cm
            &&& (body_next.next_te_line == 1u8) == s_tl
            &&& (body_next.cl_good_d == 1u8) == g_d
            &&& (body_next.cl_bad_ch == 1u8) == b_ch
            &&& (body_next.cl_enter_tws == 1u8) == enter_tws
            &&& (g_d ==> body_next.cl_next_val == (sc_in.cl_tmp * 10 + d_val) as usize)
        }),
        ({
            let te_is_val = sc_in.te_state == 18u8;
            let reset_hdr_line = fl.st_line_done == 1u8 || fl.hdr_line_end == 1u8;
            let commit_te = fl.hdr_line_end == 1u8 && sc_in.first_te_done == 0u8 && te_is_val;
            let dup_te = fl.hdr_line_end == 1u8 && sc_in.first_te_done == 1u8 && te_is_val;
            &&& te_out.first_te_done == if sc_in.first_te_done == 1u8 || commit_te { 1u8 } else { 0u8 }
            &&& te_out.is_chunked == if sc_in.is_chunked == 1u8 || (commit_te && sc_in.te_found_line == 1u8) { 1u8 } else { 0u8 }
            &&& te_out.te_bad == if sc_in.te_bad == 1u8 || (commit_te && sc_in.te_found_line == 0u8) || dup_te { 1u8 } else { 0u8 }
            &&& te_out.te_state == if reset_hdr_line { 0u8 } else if fl.line_normal == 1u8 { body_next.next_te_state } else { sc_in.te_state }
            &&& te_out.te_cm == if reset_hdr_line { 0u8 } else { body_next.next_te_cm }
            &&& te_out.te_found_line == if reset_hdr_line { 0u8 } else { body_next.next_te_line }
        }),
        ({
            let cl_is_val = sc_in.cl_state == 15u8;
            let reset_hdr_line = fl.st_line_done == 1u8 || fl.hdr_line_end == 1u8;
            let commit_cl = fl.hdr_line_end == 1u8 && sc_in.first_cl_done == 0u8 && cl_is_val;
            let dup_cl = fl.hdr_line_end == 1u8 && sc_in.first_cl_done == 1u8 && cl_is_val;
            let cl_valid_here = sc_in.cl_line_bad == 0u8 && sc_in.cl_has_digit == 1u8;
            &&& cl_out.first_cl_done == if sc_in.first_cl_done == 1u8 || commit_cl { 1u8 } else { 0u8 }
            &&& cl_out.has_cl == if sc_in.has_cl == 1u8 || (commit_cl && cl_valid_here) { 1u8 } else { 0u8 }
            &&& cl_out.cl_bad == if sc_in.cl_bad == 1u8 || (commit_cl && !cl_valid_here) || dup_cl { 1u8 } else { 0u8 }
            &&& cl_out.content_length == if commit_cl && cl_valid_here { sc_in.cl_tmp } else { sc_in.content_length }
            &&& cl_out.cl_state == if reset_hdr_line { 0u8 } else if fl.line_normal == 1u8 { body_next.next_cl_state } else { sc_in.cl_state }
            &&& cl_out.cl_tmp == if reset_hdr_line { 0usize } else if fl.line_normal == 1u8 && cl_is_val && body_next.cl_good_d == 1u8 { body_next.cl_next_val } else { sc_in.cl_tmp }
            &&& cl_out.cl_has_digit == if reset_hdr_line { 0u8 } else if sc_in.cl_has_digit == 1u8 || (fl.line_normal == 1u8 && cl_is_val && body_next.cl_good_d == 1u8) { 1u8 } else { 0u8 }
            &&& cl_out.cl_trailing_ws == if reset_hdr_line { 0u8 } else if sc_in.cl_trailing_ws == 1u8 || (fl.line_normal == 1u8 && cl_is_val && body_next.cl_enter_tws == 1u8) { 1u8 } else { 0u8 }
            &&& cl_out.cl_line_bad == if reset_hdr_line { 0u8 } else if sc_in.cl_line_bad == 1u8 || (fl.line_normal == 1u8 && cl_is_val && body_next.cl_bad_ch == 1u8) { 1u8 } else { 0u8 }
        }),
    ensures
        ({
            let (st_out, _, _) = spec_http_hdr_step(st_in, pos, b, head_flag == 1u8);
            &&& st_out.phase == st_in.phase
            &&& st_out.status_ok == st_in.status_ok
            &&& st_out.status_acc == st_in.status_acc
            &&& st_out.cur_chunk_len == st_in.cur_chunk_len
            &&& st_out.hex_nonempty == st_in.hex_nonempty
            &&& st_out.chunk_rem == st_in.chunk_rem
            &&& st_out.chunk_count == st_in.chunk_count
            &&& st_out.chunk_offs == st_in.chunk_offs
            &&& st_out.chunk_lens == st_in.chunk_lens
            &&& st_out.body_total_len == st_in.body_total_len
            &&& st_out.chunk_err == st_in.chunk_err
            &&& st_out.too_many_chunks == st_in.too_many_chunks
            &&& st_out.chunk_done == st_in.chunk_done
            &&& te_out.te_state == st_out.te_state && te_out.te_cm == st_out.te_cm
            &&& (te_out.te_found_line == 1u8) == st_out.te_found_line
            &&& (te_out.first_te_done == 1u8) == st_out.first_te_done
            &&& (te_out.is_chunked == 1u8) == st_out.is_chunked
            &&& (te_out.te_bad == 1u8) == st_out.te_bad
            &&& cl_out.cl_state == st_out.cl_state
            &&& (cl_out.first_cl_done == 1u8) == st_out.first_cl_done
            &&& (cl_out.has_cl == 1u8) == st_out.has_cl
            &&& (cl_out.cl_bad == 1u8) == st_out.cl_bad
            &&& cl_out.cl_tmp == st_out.cl_tmp
            &&& (cl_out.cl_has_digit == 1u8) == st_out.cl_has_digit
            &&& (cl_out.cl_trailing_ws == 1u8) == st_out.cl_trailing_ws
            &&& (cl_out.cl_line_bad == 1u8) == st_out.cl_line_bad
            &&& cl_out.content_length == st_out.content_length
            &&& (fl.hdr_crlf_end == 1u8 ==> (
                (te_out.first_te_done == 1u8) == st_in.first_te_done
                && (te_out.is_chunked == 1u8) == st_in.is_chunked
                && (te_out.te_bad == 1u8) == st_in.te_bad
                && (cl_out.first_cl_done == 1u8) == st_in.first_cl_done
                && (cl_out.has_cl == 1u8) == st_in.has_cl
                && (cl_out.cl_bad == 1u8) == st_in.cl_bad
            ))
        }),
{
    lemma_unpack_hdr_in_matches(sc_in, st_in, offs, lens);
    lemma_hdr_step_preserves_other_fields(st_in, pos, b, head_flag == 1u8);
    lemma_prove_hdr_te(st_in, pos, b, head_flag, sc_in, fl, body_next, te_out);
    lemma_prove_hdr_cl(st_in, pos, b, head_flag, sc_in, fl, body_next, cl_out);
    assert(fl.hdr_crlf_end == 1u8 ==> fl.hdr_line_end == 0u8);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn lemma_prove_hdr_step_le_pack(
    sc_in: HttpDeScalars,
    sc_out: HttpDeScalars,
    offs: Seq<usize>,
    lens: Seq<usize>,
    st_in: SpecHttpState,
    pos: int,
    b: u8,
    head_flag: u8,
    fl: HdrLineEvents,
    te_out: HdrTeOut,
    cl_out: HdrClOut,
    le_out: HdrLinesEndOut,
)
    requires
        sc_in.wf(),
        sc_out.wf(),
        0 <= pos < MAX_HTTP_RESP_LEN,
        head_flag <= 1u8,
        sc_in.matches_state(st_in, offs, lens),
        fl.in_hdr == if sc_in.phase == 0u8 { 1u8 } else { 0u8 },
        fl.st_line_done <= 1u8 && fl.hdr_crlf_end <= 1u8 && fl.hdr_line_end <= 1u8
            && fl.hdr_line_body <= 1u8 && fl.line_cr_at_start <= 1u8 && fl.line_normal <= 1u8
            && fl.is_cr <= 1u8,
        fl.is_cr == if b == 0x0du8 { 1u8 } else { 0u8 },
        (fl.st_line_done == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 1u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_crlf_end == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && sc_in.empty_line_cr == 1u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_line_end == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && sc_in.empty_line_cr == 0u8 && sc_in.prev_was_cr == 1u8 && b == 0x0au8),
        (fl.hdr_line_body == 1u8) <==> (fl.in_hdr == 1u8 && sc_in.in_status_line == 0u8 && !(sc_in.prev_was_cr == 1u8 && b == 0x0au8)),
        (fl.line_cr_at_start == 1u8) <==> (fl.hdr_line_body == 1u8 && sc_in.at_line_start == 1u8 && b == 0x0du8),
        te_out.first_te_done <= 1u8 && te_out.is_chunked <= 1u8 && te_out.te_bad <= 1u8
            && te_out.te_found_line <= 1u8 && cl_out.first_cl_done <= 1u8 && cl_out.has_cl <= 1u8
            && cl_out.cl_bad <= 1u8 && cl_out.cl_has_digit <= 1u8 && cl_out.cl_trailing_ws <= 1u8 && cl_out.cl_line_bad <= 1u8,
        fl.hdr_crlf_end == 1u8 ==> (
            (te_out.first_te_done == 1u8) == st_in.first_te_done
            && (te_out.is_chunked == 1u8) == st_in.is_chunked
            && (te_out.te_bad == 1u8) == st_in.te_bad
            && (cl_out.first_cl_done == 1u8) == st_in.first_cl_done
            && (cl_out.has_cl == 1u8) == st_in.has_cl
            && (cl_out.cl_bad == 1u8) == st_in.cl_bad
        ),
        ({
            let reset_hdr_line = fl.st_line_done == 1u8 || fl.hdr_line_end == 1u8;
            let hdr_status_ge_200 = sc_in.status_ok == 1u8 && sc_in.status_acc >= 200u16;
            let hdr_nodata = head_flag == 1u8 || sc_in.status_acc == 204u16 || sc_in.status_acc == 304u16;
            let hdr_te_cl_conflict = te_out.first_te_done == 1u8 && cl_out.first_cl_done == 1u8;
            let hdr_chunked_ok = te_out.is_chunked == 1u8 && te_out.te_bad == 0u8 && !hdr_te_cl_conflict;
            let hdr_raw_ok = cl_out.has_cl == 1u8 && cl_out.cl_bad == 0u8 && te_out.te_bad == 0u8 && te_out.first_te_done == 0u8;
            let p_expected: u8 = if !hdr_status_ge_200 { 13u8 } else if hdr_nodata { 12u8 } else if hdr_chunked_ok { 1u8 } else if hdr_raw_ok { 11u8 } else { 13u8 };
            let need_framing = fl.hdr_crlf_end == 1u8 && hdr_status_ge_200 && !hdr_nodata
                && te_out.is_chunked == 0u8 && cl_out.has_cl == 0u8 && te_out.te_bad == 0u8;
            &&& le_out.in_status_line == if fl.st_line_done == 1u8 { 0u8 } else { sc_in.in_status_line }
            &&& le_out.empty_line_cr == if reset_hdr_line || fl.hdr_crlf_end == 1u8 { 0u8 } else if fl.hdr_line_body == 1u8 { fl.line_cr_at_start } else { sc_in.empty_line_cr }
            &&& le_out.at_line_start == if reset_hdr_line { 1u8 } else if fl.hdr_line_body == 1u8 { 0u8 } else { sc_in.at_line_start }
            &&& le_out.prev_was_cr == if reset_hdr_line || fl.hdr_crlf_end == 1u8 { 0u8 } else if fl.in_hdr == 1u8 { fl.is_cr } else { sc_in.prev_was_cr }
            &&& le_out.found_hdr == if sc_in.found_hdr == 1u8 || fl.hdr_crlf_end == 1u8 { 1u8 } else { 0u8 }
            &&& le_out.hdr_end == if fl.hdr_crlf_end == 1u8 { (pos + 1) as usize } else { sc_in.hdr_end }
            &&& le_out.missing_framing == if sc_in.missing_framing == 1u8 || need_framing { 1u8 } else { 0u8 }
            &&& le_out.hdr_next_phase == p_expected
        }),
        sc_out == (HttpDeScalars {
            in_status_line: le_out.in_status_line,
            at_line_start: le_out.at_line_start,
            empty_line_cr: le_out.empty_line_cr,
            prev_was_cr: le_out.prev_was_cr,
            found_hdr: le_out.found_hdr,
            hdr_end: le_out.hdr_end,
            te_state: te_out.te_state,
            cl_state: cl_out.cl_state,
            te_cm: te_out.te_cm,
            te_found_line: te_out.te_found_line,
            first_te_done: te_out.first_te_done,
            is_chunked: te_out.is_chunked,
            te_bad: te_out.te_bad,
            first_cl_done: cl_out.first_cl_done,
            has_cl: cl_out.has_cl,
            cl_bad: cl_out.cl_bad,
            cl_tmp: cl_out.cl_tmp,
            cl_has_digit: cl_out.cl_has_digit,
            cl_trailing_ws: cl_out.cl_trailing_ws,
            cl_line_bad: cl_out.cl_line_bad,
            content_length: cl_out.content_length,
            missing_framing: le_out.missing_framing,
            ..sc_in
        }),
        ({
            let (st_out, _, _) = spec_http_hdr_step(st_in, pos, b, head_flag == 1u8);
            &&& st_out.phase == st_in.phase
            &&& st_out.status_ok == st_in.status_ok
            &&& st_out.status_acc == st_in.status_acc
            &&& st_out.cur_chunk_len == st_in.cur_chunk_len
            &&& st_out.hex_nonempty == st_in.hex_nonempty
            &&& st_out.chunk_rem == st_in.chunk_rem
            &&& st_out.chunk_count == st_in.chunk_count
            &&& st_out.chunk_offs == st_in.chunk_offs
            &&& st_out.chunk_lens == st_in.chunk_lens
            &&& st_out.body_total_len == st_in.body_total_len
            &&& st_out.chunk_err == st_in.chunk_err
            &&& st_out.too_many_chunks == st_in.too_many_chunks
            &&& st_out.chunk_done == st_in.chunk_done
            &&& te_out.te_state == st_out.te_state && te_out.te_cm == st_out.te_cm
            &&& (te_out.te_found_line == 1u8) == st_out.te_found_line
            &&& (te_out.first_te_done == 1u8) == st_out.first_te_done
            &&& (te_out.is_chunked == 1u8) == st_out.is_chunked
            &&& (te_out.te_bad == 1u8) == st_out.te_bad
            &&& cl_out.cl_state == st_out.cl_state
            &&& (cl_out.first_cl_done == 1u8) == st_out.first_cl_done
            &&& (cl_out.has_cl == 1u8) == st_out.has_cl
            &&& (cl_out.cl_bad == 1u8) == st_out.cl_bad
            &&& cl_out.cl_tmp == st_out.cl_tmp
            &&& (cl_out.cl_has_digit == 1u8) == st_out.cl_has_digit
            &&& (cl_out.cl_trailing_ws == 1u8) == st_out.cl_trailing_ws
            &&& (cl_out.cl_line_bad == 1u8) == st_out.cl_line_bad
            &&& cl_out.content_length == st_out.content_length
        }),
    ensures
        ({
            let (st_out, end_ev, next_p) = spec_http_hdr_step(st_in, pos, b, head_flag == 1u8);
            &&& (fl.hdr_crlf_end == 1u8) == end_ev
            &&& (end_ev ==> le_out.hdr_next_phase == next_p)
            &&& sc_out.matches_state(st_out, offs, lens)
        }),
{
    lemma_unpack_hdr_in_matches(sc_in, st_in, offs, lens);
    let (st_out, _, _) = spec_http_hdr_step(st_in, pos, b, head_flag == 1u8);
    lemma_prove_hdr_lines_end(
        st_in, pos, b, head_flag, sc_in, te_out.first_te_done, te_out.is_chunked, cl_out.first_cl_done, cl_out.has_cl, cl_out.cl_bad, te_out.te_bad, fl, le_out,
    );
    lemma_pack_hdr_out_matches(
        sc_in, sc_out, st_in, st_out, offs, lens,
        sc_in.status_ok == 1u8, sc_in.status_acc, te_out, cl_out, le_out,
    );
}

#[verifier::rlimit(25)]
#[inline(always)]
fn http_deframe_hdr_step(
    sc: &mut HttpDeScalars,
    i: usize,
    b: u8,
    active: u8,
    head_flag: u8,
    Ghost(st_in): Ghost<SpecHttpState>,
    Ghost(offs): Ghost<Seq<usize>>,
    Ghost(lens): Ghost<Seq<usize>>,
) -> (ev: (u8, u8))
    requires
        old(sc).wf(),
        old(sc).found_hdr == 1u8 ==> old(sc).phase != 0u8,
        i < MAX_HTTP_RESP_LEN,
        active <= 1u8,
        head_flag <= 1u8,
        old(sc).matches_state(st_in, offs, lens),
    ensures
        final(sc).wf(),
        ev.0 <= 1u8,
        1u8 <= ev.1 && ev.1 <= 13u8,
        final(sc).phase == old(sc).phase,
        final(sc).status_ok == old(sc).status_ok,
        final(sc).status_acc == old(sc).status_acc,
        final(sc).chunk_err == old(sc).chunk_err,
        final(sc).too_many_chunks == old(sc).too_many_chunks,
        final(sc).chunk_done == old(sc).chunk_done,
        final(sc).chunk_rem == old(sc).chunk_rem,
        final(sc).chunk_count == old(sc).chunk_count,
        final(sc).found_hdr == 0u8 ==> old(sc).found_hdr == 0u8,
        old(sc).found_hdr == 1u8 ==> (final(sc).found_hdr == 1u8 && final(sc).hdr_end == old(sc).hdr_end),
        active == 0u8 ==> (ev.0 == 0u8 && *final(sc) == *old(sc)),
        ev.0 == 1u8 ==> (
            active == 1u8 && old(sc).phase == 0u8 && final(sc).found_hdr == 1u8 && final(sc).hdr_end == i + 1
        ),
        active == 1u8 ==> {
            let (st_out, end_ev, next_p) = spec_http_hdr_step(st_in, i as int, b, head_flag == 1u8);
            &&& (ev.0 == 1u8) == end_ev
            &&& (end_ev ==> ev.1 == next_p)
            &&& final(sc).matches_state(st_out, offs, lens)
        },
{
    let ghost sc_in = *sc;
    let fl = http_deframe_hdr_scan_flags(
        sc.phase, sc.in_status_line, sc.at_line_start, sc.empty_line_cr, sc.prev_was_cr, b, active,
    );
    let body_next = http_deframe_hdr_body_char_ct(
        sc.te_state, sc.cl_state, sc.te_cm, sc.te_found_line, sc.cl_tmp, sc.cl_has_digit,
        sc.cl_trailing_ws, b, fl.b_low, fl.line_normal,
    );
    let te_out = http_deframe_hdr_te_ct(
        sc.te_state, sc.te_cm, sc.te_found_line, sc.first_te_done, sc.is_chunked, sc.te_bad,
        fl.st_line_done, fl.hdr_line_end, fl.line_normal,
        body_next.next_te_state, body_next.next_te_cm, body_next.next_te_line,
    );
    let cl_out = http_deframe_hdr_cl_ct(
        sc.cl_state, sc.first_cl_done, sc.has_cl, sc.cl_bad, sc.cl_tmp, sc.cl_has_digit,
        sc.cl_trailing_ws, sc.cl_line_bad, sc.content_length, fl.st_line_done, fl.hdr_line_end,
        fl.line_normal, body_next.next_cl_state, body_next.cl_good_d, body_next.cl_bad_ch,
        body_next.cl_enter_tws, body_next.cl_next_val,
    );
    let le_out = http_deframe_hdr_lines_end_ct(
        sc.status_ok, sc.status_acc, sc.in_status_line, sc.empty_line_cr, sc.at_line_start,
        sc.prev_was_cr, sc.found_hdr, sc.hdr_end, te_out.first_te_done, te_out.is_chunked,
        cl_out.first_cl_done, cl_out.has_cl, cl_out.cl_bad, te_out.te_bad, sc.missing_framing, i,
        head_flag, &fl,
    );
    *sc = HttpDeScalars {
        phase: sc.phase,
        status_ok: sc.status_ok,
        status_acc: sc.status_acc,
        in_status_line: le_out.in_status_line,
        at_line_start: le_out.at_line_start,
        empty_line_cr: le_out.empty_line_cr,
        prev_was_cr: le_out.prev_was_cr,
        found_hdr: le_out.found_hdr,
        hdr_end: le_out.hdr_end,
        te_state: te_out.te_state,
        cl_state: cl_out.cl_state,
        te_cm: te_out.te_cm,
        te_found_line: te_out.te_found_line,
        first_te_done: te_out.first_te_done,
        is_chunked: te_out.is_chunked,
        te_bad: te_out.te_bad,
        first_cl_done: cl_out.first_cl_done,
        has_cl: cl_out.has_cl,
        cl_bad: cl_out.cl_bad,
        cl_tmp: cl_out.cl_tmp,
        cl_has_digit: cl_out.cl_has_digit,
        cl_trailing_ws: cl_out.cl_trailing_ws,
        cl_line_bad: cl_out.cl_line_bad,
        content_length: cl_out.content_length,
        cur_chunk_len: sc.cur_chunk_len,
        hex_nonempty: sc.hex_nonempty,
        chunk_rem: sc.chunk_rem,
        chunk_count: sc.chunk_count,
        body_total_len: sc.body_total_len,
        chunk_err: sc.chunk_err,
        too_many_chunks: sc.too_many_chunks,
        chunk_done: sc.chunk_done,
        missing_framing: le_out.missing_framing,
    };
    proof {
        if active == 1u8 {
            lemma_prove_hdr_step_te_cl(
                sc_in, offs, lens, st_in, i as int, b, head_flag, fl, body_next, te_out, cl_out,
            );
            lemma_prove_hdr_step_le_pack(
                sc_in, *sc, offs, lens, st_in, i as int, b, head_flag, fl, te_out, cl_out, le_out,
            );
        } else {
            assert(fl.in_hdr == 0u8 && fl.st_line_done == 0u8 && fl.hdr_crlf_end == 0u8
                && fl.hdr_line_end == 0u8 && fl.hdr_line_body == 0u8
                && fl.line_cr_at_start == 0u8 && fl.line_normal == 0u8);
            assert(*sc == sc_in);
        }
    }
    (fl.hdr_crlf_end, le_out.hdr_next_phase)
}

struct ChunkSizeOpenOut {
    cur_chunk_len: usize,
    hex_nonempty: u8,
    chunk_count: usize,
    body_total_len: usize,
    chunk_err: u8,
    too_many_chunks: u8,
    csize_ext: u8,
    csize_cr: u8,
    cslf_zero: u8,
    do_write_chunk: u8,
}

#[verifier::rlimit(30)]
#[inline(always)]
fn http_deframe_chunk_size_open_ct(
    phase: u8,
    active: u8,
    i: usize,
    b: u8,
    cur_chunk_len_in: usize,
    hex_nonempty_in: u8,
    chunk_count_in: usize,
    body_total_len_in: usize,
    chunk_err_in: u8,
    too_many_chunks_in: u8,
    chunk_offs: &mut [usize; MAX_HTTP_CHUNKS],
    chunk_lens: &mut [usize; MAX_HTTP_CHUNKS],
) -> (out: ChunkSizeOpenOut)
    requires
        phase <= 13u8,
        active <= 1u8,
        i < MAX_HTTP_RESP_LEN,
        cur_chunk_len_in <= MAX_HTTP_RESP_LEN,
        hex_nonempty_in <= 1u8,
        chunk_count_in <= MAX_HTTP_CHUNKS,
        body_total_len_in <= MAX_HTTP_RESP_LEN,
        chunk_err_in <= 1u8,
        too_many_chunks_in <= 1u8,
        phase == 0u8 ==> (chunk_err_in == 0u8 && too_many_chunks_in == 0u8),
        (1u8 <= phase && phase <= 10u8) ==> (chunk_err_in == 0u8 && too_many_chunks_in == 0u8),
        forall|k: int| 0 <= k < MAX_HTTP_CHUNKS ==> (
            old(chunk_offs)@[k] <= MAX_HTTP_RESP_LEN && old(chunk_lens)@[k] <= MAX_HTTP_RESP_LEN
        ),
    ensures
        out.cur_chunk_len <= MAX_HTTP_RESP_LEN,
        out.hex_nonempty <= 1u8,
        out.chunk_count <= MAX_HTTP_CHUNKS,
        out.body_total_len <= MAX_HTTP_RESP_LEN,
        out.chunk_err <= 1u8,
        out.too_many_chunks <= 1u8,
        out.csize_ext <= 1u8,
        out.csize_cr <= 1u8,
        out.cslf_zero <= 1u8,
        out.do_write_chunk <= 1u8,
        (out.csize_ext == 1u8) <==> (active == 1u8 && phase == 1u8 && spec_hex_nibble(b).is_none() && (b == 0x3bu8 || b == 0x20u8 || b == 0x09u8) && hex_nonempty_in == 1u8),
        (out.csize_cr == 1u8) <==> (active == 1u8 && phase == 1u8 && spec_hex_nibble(b).is_none() && b == 0x0du8 && hex_nonempty_in == 1u8),
        (out.cslf_zero == 1u8) <==> (active == 1u8 && phase == 3u8 && b == 0x0au8 && cur_chunk_len_in == 0),
        (out.do_write_chunk == 1u8) <==> (active == 1u8 && phase == 3u8 && b == 0x0au8 && cur_chunk_len_in != 0 && chunk_count_in < MAX_HTTP_CHUNKS && cur_chunk_len_in <= MAX_HTTP_RESP_LEN - body_total_len_in),
        forall|k: int| 0 <= k < MAX_HTTP_CHUNKS ==> (
            final(chunk_offs)@[k] <= MAX_HTTP_RESP_LEN && final(chunk_lens)@[k] <= MAX_HTTP_RESP_LEN
        ),
        out.do_write_chunk == 1u8 ==> (
            final(chunk_offs)@[chunk_count_in as int] == i + 1
            && final(chunk_lens)@[chunk_count_in as int] == cur_chunk_len_in
            && forall|k: int| 0 <= k < MAX_HTTP_CHUNKS && k != chunk_count_in ==> (
                final(chunk_offs)@[k] == old(chunk_offs)@[k] && final(chunk_lens)@[k] == old(chunk_lens)@[k]
            )
        ),
        out.do_write_chunk == 0u8 ==> (
            final(chunk_offs)@ =~= old(chunk_offs)@ && final(chunk_lens)@ =~= old(chunk_lens)@
        ),
        (active == 0u8 || (phase != 1u8 && phase != 3u8)) ==> (
            out.cur_chunk_len == cur_chunk_len_in
            && out.hex_nonempty == hex_nonempty_in
            && out.chunk_count == chunk_count_in
            && out.body_total_len == body_total_len_in
            && out.chunk_err == chunk_err_in
            && out.too_many_chunks == too_many_chunks_in
            && out.csize_ext == 0u8
            && out.csize_cr == 0u8
            && out.cslf_zero == 0u8
            && out.do_write_chunk == 0u8
        ),
        (active == 1u8 && phase == 1u8) ==> {
            let nib_opt = spec_hex_nibble(b);
            let is_ext_sep = b == 0x3bu8 || b == 0x20u8 || b == 0x09u8;
            let is_cr = b == 0x0du8;
            if nib_opt.is_some() {
                let can_shift = cur_chunk_len_in <= (MAX_HTTP_RESP_LEN / 16);
                let safe = if can_shift { cur_chunk_len_in } else { 0usize };
                let cand = (safe * 16 + (nib_opt.unwrap() as usize)) as usize;
                if can_shift && cand <= MAX_HTTP_RESP_LEN {
                    &&& out.cur_chunk_len == cand
                    &&& out.hex_nonempty == 1u8
                    &&& out.chunk_err == 0u8
                    &&& out.too_many_chunks == 0u8
                    &&& out.chunk_count == chunk_count_in
                    &&& out.body_total_len == body_total_len_in
                } else {
                    &&& out.cur_chunk_len == cur_chunk_len_in
                    &&& out.hex_nonempty == hex_nonempty_in
                    &&& out.chunk_err == 1u8
                    &&& out.too_many_chunks == 0u8
                    &&& out.chunk_count == chunk_count_in
                    &&& out.body_total_len == body_total_len_in
                }
            } else {
                &&& out.cur_chunk_len == cur_chunk_len_in
                &&& out.hex_nonempty == hex_nonempty_in
                &&& out.too_many_chunks == 0u8
                &&& out.chunk_count == chunk_count_in
                &&& out.body_total_len == body_total_len_in
                &&& out.chunk_err == if (is_ext_sep || is_cr) && hex_nonempty_in == 1u8 { 0u8 } else { 1u8 }
            }
        },
        (active == 1u8 && phase == 3u8) ==> {
            &&& out.cur_chunk_len == cur_chunk_len_in
            &&& out.hex_nonempty == hex_nonempty_in
            &&& if b != 0x0au8 {
                out.chunk_err == 1u8 && out.too_many_chunks == 0u8 && out.chunk_count == chunk_count_in && out.body_total_len == body_total_len_in
            } else if cur_chunk_len_in == 0 {
                out.chunk_err == 0u8 && out.too_many_chunks == 0u8 && out.chunk_count == chunk_count_in && out.body_total_len == body_total_len_in
            } else if chunk_count_in >= MAX_HTTP_CHUNKS {
                out.chunk_err == 0u8 && out.too_many_chunks == 1u8 && out.chunk_count == chunk_count_in && out.body_total_len == body_total_len_in
            } else if cur_chunk_len_in > MAX_HTTP_RESP_LEN - body_total_len_in {
                out.chunk_err == 1u8 && out.too_many_chunks == 0u8 && out.chunk_count == chunk_count_in && out.body_total_len == body_total_len_in
            } else {
                out.chunk_err == 0u8 && out.too_many_chunks == 0u8 && out.chunk_count == chunk_count_in + 1 && out.body_total_len == body_total_len_in + cur_chunk_len_in
            }
        },
{
    let is_cr = ct_eq_u8(b, 0x0du8);
    let is_lf = ct_eq_u8(b, 0x0au8);
    let p_csize = ct_and1(active, ct_eq_u8(phase, 1u8));
    let p_cslf = ct_and1(active, ct_eq_u8(phase, 3u8));

    let (nib, nib_ok) = ct_hex_nibble(b);
    let is_ext_sep = ct_or1(ct_eq_u8(b, 0x3bu8), ct_or1(ct_eq_u8(b, 0x20u8), ct_eq_u8(b, 0x09u8)));
    let can_shift_c = ct_lt_usize(cur_chunk_len_in, MAX_HTTP_RESP_LEN / 16 + 1);
    let safe_c = ct_select_usize(0, cur_chunk_len_in, can_shift_c);
    let cand_c = safe_c * 16 + (nib as usize);
    let csize_hex_fit = ct_and1(can_shift_c, ct_lt_usize(cand_c, MAX_HTTP_RESP_LEN + 1));
    let csize_hex_ok = ct_and1(ct_and1(p_csize, nib_ok), csize_hex_fit);
    let csize_hex_ovf = ct_and1(ct_and1(p_csize, nib_ok), ct_not1(csize_hex_fit));
    let csize_ext = ct_and1(ct_and1(ct_and1(p_csize, ct_not1(nib_ok)), is_ext_sep), hex_nonempty_in);
    let csize_cr = ct_and1(ct_and1(ct_and1(p_csize, ct_not1(nib_ok)), is_cr), hex_nonempty_in);
    let csize_bad = ct_and1(
        ct_and1(p_csize, ct_not1(nib_ok)),
        ct_and1(ct_not1(csize_ext), ct_not1(csize_cr)),
    );

    let cur_chunk_len = ct_select_usize(cur_chunk_len_in, cand_c, csize_hex_ok);
    let hex_nonempty = ct_or1(hex_nonempty_in, csize_hex_ok);

    let cslf_ok = ct_and1(p_cslf, is_lf);
    let cslf_bad = ct_and1(p_cslf, ct_not1(is_lf));
    let c_is_zero = ct_eq_usize(cur_chunk_len_in, 0);
    let do_start_chunk = ct_and1(cslf_ok, ct_not1(c_is_zero));
    let under_cap = ct_lt_usize(chunk_count_in, MAX_HTTP_CHUNKS);
    let fits_body = ct_lt_usize(cur_chunk_len_in, (MAX_HTTP_RESP_LEN + 1) - body_total_len_in);
    let slot_ok = ct_and1(under_cap, fits_body);
    let do_write_chunk = ct_and1(do_start_chunk, slot_ok);
    let too_many_chunks = ct_or1(too_many_chunks_in, ct_and1(do_start_chunk, ct_not1(under_cap)));
    let chunk_err = ct_or1(
        chunk_err_in,
        ct_or1(
            ct_or1(csize_hex_ovf, csize_bad),
            ct_or1(cslf_bad, ct_and1(ct_and1(do_start_chunk, under_cap), ct_not1(fits_body))),
        ),
    );

    store_chunk_desc_ct(
        chunk_offs,
        chunk_lens,
        chunk_count_in,
        i + 1,
        cur_chunk_len_in,
        do_write_chunk,
    );
    let chunk_count = chunk_count_in + (do_write_chunk as usize);
    let body_total_len = ct_select_usize(body_total_len_in, body_total_len_in + cur_chunk_len_in, do_write_chunk);
    ChunkSizeOpenOut {
        cur_chunk_len,
        hex_nonempty,
        chunk_count,
        body_total_len,
        chunk_err,
        too_many_chunks,
        csize_ext,
        csize_cr,
        cslf_zero: ct_and1(cslf_ok, c_is_zero),
        do_write_chunk,
    }
}

struct ChunkTrailerOut {
    cur_chunk_len: usize,
    hex_nonempty: u8,
    chunk_rem: usize,
    chunk_err: u8,
    chunk_done: u8,
    p_cext_cr: u8,
    cdata_done: u8,
    p_cdcr_cr: u8,
    cdlf_ok: u8,
    p_trls_cr: u8,
    p_trls_noncr: u8,
    p_trl_cr: u8,
    p_trllf_lf: u8,
    trendlf_ok: u8,
}

#[inline(always)]
fn http_deframe_chunk_trailer_ct(
    phase: u8,
    active: u8,
    b: u8,
    cur_chunk_len_in: usize,
    hex_nonempty_in: u8,
    chunk_rem_in: usize,
    chunk_err_in: u8,
    chunk_done_in: u8,
    do_write_chunk: u8,
) -> (out: ChunkTrailerOut)
    requires
        phase <= 13u8,
        active <= 1u8,
        cur_chunk_len_in <= MAX_HTTP_RESP_LEN,
        hex_nonempty_in <= 1u8,
        chunk_rem_in <= MAX_HTTP_RESP_LEN,
        chunk_err_in <= 1u8,
        chunk_done_in <= 1u8,
        do_write_chunk <= 1u8,
        phase == 4u8 ==> chunk_rem_in >= 1,
        do_write_chunk == 1u8 ==> (active == 1u8 && phase == 3u8),
        (1u8 <= phase && phase <= 10u8) ==> chunk_done_in == 0u8,
    ensures
        out.cur_chunk_len <= MAX_HTTP_RESP_LEN,
        out.hex_nonempty <= 1u8,
        out.chunk_rem <= MAX_HTTP_RESP_LEN,
        out.chunk_err <= 1u8,
        out.chunk_done <= 1u8,
        out.p_cext_cr <= 1u8 && out.cdata_done <= 1u8 && out.p_cdcr_cr <= 1u8 && out.cdlf_ok <= 1u8
            && out.p_trls_cr <= 1u8 && out.p_trls_noncr <= 1u8 && out.p_trl_cr <= 1u8
            && out.p_trllf_lf <= 1u8 && out.trendlf_ok <= 1u8,
        (out.p_cext_cr == 1u8) <==> (active == 1u8 && phase == 2u8 && b == 0x0du8),
        (out.cdata_done == 1u8) <==> (active == 1u8 && phase == 4u8 && out.chunk_rem == 0),
        (out.p_cdcr_cr == 1u8) <==> (active == 1u8 && phase == 5u8 && b == 0x0du8),
        (out.cdlf_ok == 1u8) <==> (active == 1u8 && phase == 6u8 && b == 0x0au8),
        (out.p_trls_cr == 1u8) <==> (active == 1u8 && phase == 7u8 && b == 0x0du8),
        (out.p_trls_noncr == 1u8) <==> (active == 1u8 && phase == 7u8 && b != 0x0du8),
        (out.p_trl_cr == 1u8) <==> (active == 1u8 && phase == 8u8 && b == 0x0du8),
        (out.p_trllf_lf == 1u8) <==> (active == 1u8 && phase == 9u8 && b == 0x0au8),
        (out.trendlf_ok == 1u8) <==> (active == 1u8 && phase == 10u8 && b == 0x0au8),
        active == 0u8 ==> (
            out.cur_chunk_len == cur_chunk_len_in
            && out.hex_nonempty == hex_nonempty_in
            && out.chunk_rem == chunk_rem_in
            && out.chunk_err == chunk_err_in
            && out.chunk_done == chunk_done_in
        ),
        (active == 1u8 && phase == 4u8) ==> (
            out.cur_chunk_len == cur_chunk_len_in
            && out.hex_nonempty == hex_nonempty_in
            && out.chunk_rem == chunk_rem_in - 1
            && out.chunk_err == chunk_err_in
            && out.chunk_done == chunk_done_in
        ),
        (active == 1u8 && (phase == 5u8 || phase == 9u8 || phase == 10u8)) ==> (
            out.cur_chunk_len == cur_chunk_len_in
            && out.hex_nonempty == hex_nonempty_in
            && out.chunk_rem == chunk_rem_in
            && out.chunk_err == (if (phase == 5u8 && b != 0x0du8) || (phase != 5u8 && b != 0x0au8) { 1u8 } else { chunk_err_in })
            && out.chunk_done == (if phase == 10u8 && b == 0x0au8 { 1u8 } else { chunk_done_in })
        ),
        (active == 1u8 && phase == 6u8) ==> (
            out.cur_chunk_len == (if b == 0x0au8 { 0usize } else { cur_chunk_len_in })
            && out.hex_nonempty == (if b == 0x0au8 { 0u8 } else { hex_nonempty_in })
            && out.chunk_rem == chunk_rem_in
            && out.chunk_err == (if b != 0x0au8 { 1u8 } else { chunk_err_in })
            && out.chunk_done == chunk_done_in
        ),
        (active == 1u8 && phase != 4u8 && phase != 5u8 && phase != 6u8 && phase != 9u8 && phase != 10u8) ==> (
            out.cur_chunk_len == cur_chunk_len_in
            && out.hex_nonempty == hex_nonempty_in
            && out.chunk_rem == (if do_write_chunk == 1u8 { cur_chunk_len_in } else { chunk_rem_in })
            && out.chunk_err == chunk_err_in
            && out.chunk_done == chunk_done_in
        ),
{
    let is_cr = ct_eq_u8(b, 0x0du8);
    let is_lf = ct_eq_u8(b, 0x0au8);

    let p_cext = ct_and1(active, ct_eq_u8(phase, 2u8));
    let p_cdata = ct_and1(active, ct_eq_u8(phase, 4u8));
    let p_cdcr = ct_and1(active, ct_eq_u8(phase, 5u8));
    let p_cdlf = ct_and1(active, ct_eq_u8(phase, 6u8));
    let p_trls = ct_and1(active, ct_eq_u8(phase, 7u8));
    let p_trl = ct_and1(active, ct_eq_u8(phase, 8u8));
    let p_trllf = ct_and1(active, ct_eq_u8(phase, 9u8));
    let p_trendlf = ct_and1(active, ct_eq_u8(phase, 10u8));

    let rem_nz = ct_not1(ct_eq_usize(chunk_rem_in, 0));
    let rem_dec_amt = ct_and1(p_cdata, rem_nz) as usize;
    let rem_after_step = chunk_rem_in - ct_select_usize(0, rem_dec_amt, p_cdata);
    let chunk_rem = ct_select_usize(rem_after_step, cur_chunk_len_in, do_write_chunk);

    let cdata_done = ct_and1(p_cdata, ct_eq_usize(chunk_rem, 0));
    let cdcr_bad = ct_and1(p_cdcr, ct_not1(is_cr));
    let cdlf_ok = ct_and1(p_cdlf, is_lf);
    let cdlf_bad = ct_and1(p_cdlf, ct_not1(is_lf));
    let cur_chunk_len = ct_select_usize(cur_chunk_len_in, 0, cdlf_ok);
    let hex_nonempty = ct_select_u8(hex_nonempty_in, 0, cdlf_ok);

    let trllf_bad = ct_and1(p_trllf, ct_not1(is_lf));
    let trendlf_ok = ct_and1(p_trendlf, is_lf);
    let trendlf_bad = ct_and1(p_trendlf, ct_not1(is_lf));
    let chunk_err = ct_or1(
        chunk_err_in,
        ct_or1(ct_or1(cdcr_bad, cdlf_bad), ct_or1(trllf_bad, trendlf_bad)),
    );
    let chunk_done = ct_or1(chunk_done_in, trendlf_ok);

    ChunkTrailerOut {
        cur_chunk_len,
        hex_nonempty,
        chunk_rem,
        chunk_err,
        chunk_done,
        p_cext_cr: ct_and1(p_cext, is_cr),
        cdata_done,
        p_cdcr_cr: ct_and1(p_cdcr, is_cr),
        cdlf_ok,
        p_trls_cr: ct_and1(p_trls, is_cr),
        p_trls_noncr: ct_and1(p_trls, ct_not1(is_cr)),
        p_trl_cr: ct_and1(p_trl, is_cr),
        p_trllf_lf: ct_and1(p_trllf, is_lf),
        trendlf_ok,
    }
}

#[inline(always)]
fn http_deframe_select_next_phase_ct(
    phase: u8,
    active: u8,
    hdr_crlf_end: u8,
    hdr_next_phase: u8,
    so: &ChunkSizeOpenOut,
    to: &ChunkTrailerOut,
) -> (next_phase: u8)
    requires
        phase <= 13u8,
        active <= 1u8,
        hdr_crlf_end <= 1u8,
        hdr_next_phase <= 13u8,
        so.chunk_err <= 1u8 && so.too_many_chunks <= 1u8 && so.csize_ext <= 1u8
            && so.csize_cr <= 1u8 && so.cslf_zero <= 1u8 && so.do_write_chunk <= 1u8,
        to.chunk_err <= 1u8 && to.p_cext_cr <= 1u8 && to.cdata_done <= 1u8
            && to.p_cdcr_cr <= 1u8 && to.cdlf_ok <= 1u8 && to.p_trls_cr <= 1u8
            && to.p_trls_noncr <= 1u8 && to.p_trl_cr <= 1u8 && to.p_trllf_lf <= 1u8 && to.trendlf_ok <= 1u8,
        hdr_crlf_end == 1u8 ==> (active == 1u8 && phase == 0u8 && to.chunk_err == 0u8 && so.too_many_chunks == 0u8),
        active == 0u8 ==> hdr_crlf_end == 0u8,
        (so.csize_ext == 1u8 || so.csize_cr == 1u8) ==> (active == 1u8 && phase == 1u8),
        to.p_cext_cr == 1u8 ==> (active == 1u8 && phase == 2u8),
        (so.cslf_zero == 1u8 || so.do_write_chunk == 1u8) ==> (active == 1u8 && phase == 3u8),
        to.cdata_done == 1u8 ==> (active == 1u8 && phase == 4u8),
        to.p_cdcr_cr == 1u8 ==> (active == 1u8 && phase == 5u8),
        to.cdlf_ok == 1u8 ==> (active == 1u8 && phase == 6u8),
        (to.p_trls_cr == 1u8 || to.p_trls_noncr == 1u8) ==> (active == 1u8 && phase == 7u8),
        to.p_trl_cr == 1u8 ==> (active == 1u8 && phase == 8u8),
        to.p_trllf_lf == 1u8 ==> (active == 1u8 && phase == 9u8),
        to.trendlf_ok == 1u8 ==> (active == 1u8 && phase == 10u8),
        !(to.p_trls_cr == 1u8 && to.p_trls_noncr == 1u8),
        !(so.csize_ext == 1u8 && so.csize_cr == 1u8),
        !(so.cslf_zero == 1u8 && so.do_write_chunk == 1u8),
    ensures
        next_phase <= 13u8,
        active == 0u8 ==> next_phase == phase,
        active == 1u8 ==> {
            if to.chunk_err == 1u8 || so.too_many_chunks == 1u8 {
                next_phase == 13u8
            } else if phase == 0u8 {
                next_phase == if hdr_crlf_end == 1u8 { hdr_next_phase } else { 0u8 }
            } else if phase == 1u8 {
                next_phase == if so.csize_ext == 1u8 { 2u8 } else if so.csize_cr == 1u8 { 3u8 } else { 1u8 }
            } else if phase == 2u8 {
                next_phase == if to.p_cext_cr == 1u8 { 3u8 } else { 2u8 }
            } else if phase == 3u8 {
                next_phase == if so.cslf_zero == 1u8 { 7u8 } else if so.do_write_chunk == 1u8 { 4u8 } else { 3u8 }
            } else if phase == 4u8 {
                next_phase == if to.cdata_done == 1u8 { 5u8 } else { 4u8 }
            } else if phase == 5u8 {
                next_phase == if to.p_cdcr_cr == 1u8 { 6u8 } else { 5u8 }
            } else if phase == 6u8 {
                next_phase == if to.cdlf_ok == 1u8 { 1u8 } else { 6u8 }
            } else if phase == 7u8 {
                next_phase == if to.p_trls_cr == 1u8 { 10u8 } else if to.p_trls_noncr == 1u8 { 8u8 } else { 7u8 }
            } else if phase == 8u8 {
                next_phase == if to.p_trl_cr == 1u8 { 9u8 } else { 8u8 }
            } else if phase == 9u8 {
                next_phase == if to.p_trllf_lf == 1u8 { 7u8 } else { 9u8 }
            } else if phase == 10u8 {
                next_phase == if to.trendlf_ok == 1u8 { 12u8 } else { 10u8 }
            } else {
                next_phase == phase
            }
        },
{
    let mut next_p = phase;
    next_p = ct_select_u8(next_p, hdr_next_phase, hdr_crlf_end);
    next_p = ct_select_u8(next_p, 2u8, so.csize_ext);
    next_p = ct_select_u8(next_p, 3u8, so.csize_cr);
    next_p = ct_select_u8(next_p, 3u8, to.p_cext_cr);
    next_p = ct_select_u8(next_p, 7u8, so.cslf_zero);
    next_p = ct_select_u8(next_p, 4u8, so.do_write_chunk);
    next_p = ct_select_u8(next_p, 5u8, to.cdata_done);
    next_p = ct_select_u8(next_p, 6u8, to.p_cdcr_cr);
    next_p = ct_select_u8(next_p, 1u8, to.cdlf_ok);
    next_p = ct_select_u8(next_p, 10u8, to.p_trls_cr);
    next_p = ct_select_u8(next_p, 8u8, to.p_trls_noncr);
    next_p = ct_select_u8(next_p, 9u8, to.p_trl_cr);
    next_p = ct_select_u8(next_p, 7u8, to.p_trllf_lf);
    next_p = ct_select_u8(next_p, 12u8, to.trendlf_ok);
    next_p = ct_select_u8(next_p, 13u8, ct_and1(active, ct_or1(to.chunk_err, so.too_many_chunks)));
    ct_select_u8(phase, next_p, active)
}

proof fn lemma_prove_chunk_step_matches(
    sc_in: HttpDeScalars,
    sc_out: HttpDeScalars,
    pre_offs: Seq<usize>,
    pre_lens: Seq<usize>,
    post_offs: Seq<usize>,
    post_lens: Seq<usize>,
    i: int,
    b: u8,
    hdr_crlf_end: bool,
    hdr_next_phase: u8,
    so: ChunkSizeOpenOut,
    to: ChunkTrailerOut,
    st_in: SpecHttpState,
)
    requires
        sc_in.wf(),
        sc_out.wf(),
        0 <= i < MAX_HTTP_RESP_LEN,
        hdr_next_phase <= 13u8,
        so.chunk_err <= 1u8 && so.too_many_chunks <= 1u8 && so.csize_ext <= 1u8
            && so.csize_cr <= 1u8 && so.cslf_zero <= 1u8 && so.do_write_chunk <= 1u8,
        to.chunk_err <= 1u8 && to.chunk_done <= 1u8 && to.p_cext_cr <= 1u8 && to.cdata_done <= 1u8
            && to.p_cdcr_cr <= 1u8 && to.cdlf_ok <= 1u8 && to.p_trls_cr <= 1u8
            && to.p_trls_noncr <= 1u8 && to.p_trl_cr <= 1u8 && to.p_trllf_lf <= 1u8 && to.trendlf_ok <= 1u8,
        sc_in.matches_state(st_in, pre_offs, pre_lens),
        pre_offs.len() == MAX_HTTP_CHUNKS && pre_lens.len() == MAX_HTTP_CHUNKS,
        post_offs.len() == MAX_HTTP_CHUNKS && post_lens.len() == MAX_HTTP_CHUNKS,
        sc_in.phase == 0u8 ==> (sc_in.chunk_err == 0u8 && sc_in.too_many_chunks == 0u8),
        (1u8 <= sc_in.phase && sc_in.phase <= 10u8) ==> (
            sc_in.chunk_err == 0u8 && sc_in.too_many_chunks == 0u8 && sc_in.chunk_done == 0u8 && sc_in.found_hdr == 1u8 && sc_in.hdr_end <= i
        ),
        sc_in.phase != 13u8 ==> (sc_in.chunk_err == 0u8 && sc_in.too_many_chunks == 0u8),
        sc_in.phase == 4u8 ==> (sc_in.chunk_rem >= 1 && sc_in.chunk_count >= 1),
        (so.csize_ext == 1u8) <==> (sc_in.phase == 1u8 && spec_hex_nibble(b).is_none() && (b == 0x3bu8 || b == 0x20u8 || b == 0x09u8) && sc_in.hex_nonempty == 1u8),
        (so.csize_cr == 1u8) <==> (sc_in.phase == 1u8 && spec_hex_nibble(b).is_none() && b == 0x0du8 && sc_in.hex_nonempty == 1u8),
        (so.cslf_zero == 1u8) <==> (sc_in.phase == 3u8 && b == 0x0au8 && sc_in.cur_chunk_len == 0),
        (so.do_write_chunk == 1u8) <==> (sc_in.phase == 3u8 && b == 0x0au8 && sc_in.cur_chunk_len != 0 && sc_in.chunk_count < MAX_HTTP_CHUNKS && sc_in.cur_chunk_len <= MAX_HTTP_RESP_LEN - sc_in.body_total_len),
        so.do_write_chunk == 1u8 ==> (
            post_offs[sc_in.chunk_count as int] == ((i + 1) as usize)
            && post_lens[sc_in.chunk_count as int] == sc_in.cur_chunk_len
            && forall|k: int| 0 <= k < MAX_HTTP_CHUNKS && k != (sc_in.chunk_count as int) ==> (
                post_offs[k] == pre_offs[k] && post_lens[k] == pre_lens[k]
            )
        ),
        so.do_write_chunk == 0u8 ==> (post_offs =~= pre_offs && post_lens =~= pre_lens),
        (sc_in.phase != 1u8 && sc_in.phase != 3u8) ==> (
            so.cur_chunk_len == sc_in.cur_chunk_len
            && so.hex_nonempty == sc_in.hex_nonempty
            && so.chunk_count == sc_in.chunk_count
            && so.body_total_len == sc_in.body_total_len
            && so.chunk_err == sc_in.chunk_err
            && so.too_many_chunks == sc_in.too_many_chunks
        ),
        sc_in.phase == 1u8 ==> {
            let nib_opt = spec_hex_nibble(b);
            let is_ext_sep = b == 0x3bu8 || b == 0x20u8 || b == 0x09u8;
            let is_cr = b == 0x0du8;
            if nib_opt.is_some() {
                let can_shift = sc_in.cur_chunk_len <= (MAX_HTTP_RESP_LEN / 16);
                let safe = if can_shift { sc_in.cur_chunk_len } else { 0usize };
                let cand = (safe * 16 + (nib_opt.unwrap() as usize)) as usize;
                if can_shift && cand <= MAX_HTTP_RESP_LEN {
                    so.cur_chunk_len == cand && so.hex_nonempty == 1u8 && so.chunk_err == 0u8 && so.too_many_chunks == 0u8
                        && so.chunk_count == sc_in.chunk_count && so.body_total_len == sc_in.body_total_len
                } else {
                    so.cur_chunk_len == sc_in.cur_chunk_len && so.hex_nonempty == sc_in.hex_nonempty && so.chunk_err == 1u8
                        && so.too_many_chunks == 0u8 && so.chunk_count == sc_in.chunk_count && so.body_total_len == sc_in.body_total_len
                }
            } else {
                so.cur_chunk_len == sc_in.cur_chunk_len && so.hex_nonempty == sc_in.hex_nonempty && so.too_many_chunks == 0u8
                    && so.chunk_count == sc_in.chunk_count && so.body_total_len == sc_in.body_total_len
                    && so.chunk_err == if (is_ext_sep || is_cr) && sc_in.hex_nonempty == 1u8 { 0u8 } else { 1u8 }
            }
        },
        sc_in.phase == 3u8 ==> {
            &&& so.cur_chunk_len == sc_in.cur_chunk_len
            &&& so.hex_nonempty == sc_in.hex_nonempty
            &&& if b != 0x0au8 {
                so.chunk_err == 1u8 && so.too_many_chunks == 0u8 && so.chunk_count == sc_in.chunk_count && so.body_total_len == sc_in.body_total_len
            } else if sc_in.cur_chunk_len == 0 {
                so.chunk_err == 0u8 && so.too_many_chunks == 0u8 && so.chunk_count == sc_in.chunk_count && so.body_total_len == sc_in.body_total_len
            } else if sc_in.chunk_count >= MAX_HTTP_CHUNKS {
                so.chunk_err == 0u8 && so.too_many_chunks == 1u8 && so.chunk_count == sc_in.chunk_count && so.body_total_len == sc_in.body_total_len
            } else if sc_in.cur_chunk_len > MAX_HTTP_RESP_LEN - sc_in.body_total_len {
                so.chunk_err == 1u8 && so.too_many_chunks == 0u8 && so.chunk_count == sc_in.chunk_count && so.body_total_len == sc_in.body_total_len
            } else {
                so.chunk_err == 0u8 && so.too_many_chunks == 0u8 && so.chunk_count == sc_in.chunk_count + 1 && so.body_total_len == sc_in.body_total_len + sc_in.cur_chunk_len
            }
        },
        (to.p_cext_cr == 1u8) <==> (sc_in.phase == 2u8 && b == 0x0du8),
        (to.cdata_done == 1u8) <==> (sc_in.phase == 4u8 && to.chunk_rem == 0),
        (to.p_cdcr_cr == 1u8) <==> (sc_in.phase == 5u8 && b == 0x0du8),
        (to.cdlf_ok == 1u8) <==> (sc_in.phase == 6u8 && b == 0x0au8),
        (to.p_trls_cr == 1u8) <==> (sc_in.phase == 7u8 && b == 0x0du8),
        (to.p_trls_noncr == 1u8) <==> (sc_in.phase == 7u8 && b != 0x0du8),
        (to.p_trl_cr == 1u8) <==> (sc_in.phase == 8u8 && b == 0x0du8),
        (to.p_trllf_lf == 1u8) <==> (sc_in.phase == 9u8 && b == 0x0au8),
        (to.trendlf_ok == 1u8) <==> (sc_in.phase == 10u8 && b == 0x0au8),
        sc_in.phase == 4u8 ==> (
            to.cur_chunk_len == so.cur_chunk_len && to.hex_nonempty == so.hex_nonempty
            && to.chunk_rem == sc_in.chunk_rem - 1 && to.chunk_err == so.chunk_err && to.chunk_done == sc_in.chunk_done
        ),
        (sc_in.phase == 5u8 || sc_in.phase == 9u8 || sc_in.phase == 10u8) ==> (
            to.cur_chunk_len == so.cur_chunk_len && to.hex_nonempty == so.hex_nonempty
            && to.chunk_rem == sc_in.chunk_rem
            && to.chunk_err == (if (sc_in.phase == 5u8 && b != 0x0du8) || (sc_in.phase != 5u8 && b != 0x0au8) { 1u8 } else { so.chunk_err })
            && to.chunk_done == (if sc_in.phase == 10u8 && b == 0x0au8 { 1u8 } else { sc_in.chunk_done })
        ),
        sc_in.phase == 6u8 ==> (
            to.cur_chunk_len == (if b == 0x0au8 { 0usize } else { so.cur_chunk_len })
            && to.hex_nonempty == (if b == 0x0au8 { 0u8 } else { so.hex_nonempty })
            && to.chunk_rem == sc_in.chunk_rem
            && to.chunk_err == (if b != 0x0au8 { 1u8 } else { so.chunk_err })
            && to.chunk_done == sc_in.chunk_done
        ),
        (sc_in.phase != 4u8 && sc_in.phase != 5u8 && sc_in.phase != 6u8 && sc_in.phase != 9u8 && sc_in.phase != 10u8) ==> (
            to.cur_chunk_len == so.cur_chunk_len && to.hex_nonempty == so.hex_nonempty
            && to.chunk_rem == (if so.do_write_chunk == 1u8 { so.cur_chunk_len } else { sc_in.chunk_rem })
            && to.chunk_err == so.chunk_err && to.chunk_done == sc_in.chunk_done
        ),
        sc_out == (HttpDeScalars {
            phase: sc_out.phase,
            cur_chunk_len: to.cur_chunk_len,
            hex_nonempty: to.hex_nonempty,
            chunk_rem: to.chunk_rem,
            chunk_count: so.chunk_count,
            body_total_len: so.body_total_len,
            chunk_err: to.chunk_err,
            too_many_chunks: so.too_many_chunks,
            chunk_done: to.chunk_done,
            ..sc_in
        }),
        ({
            if to.chunk_err == 1u8 || so.too_many_chunks == 1u8 {
                sc_out.phase == 13u8
            } else if sc_in.phase == 0u8 {
                sc_out.phase == if hdr_crlf_end { hdr_next_phase } else { 0u8 }
            } else if sc_in.phase == 1u8 {
                sc_out.phase == if so.csize_ext == 1u8 { 2u8 } else if so.csize_cr == 1u8 { 3u8 } else { 1u8 }
            } else if sc_in.phase == 2u8 {
                sc_out.phase == if to.p_cext_cr == 1u8 { 3u8 } else { 2u8 }
            } else if sc_in.phase == 3u8 {
                sc_out.phase == if so.cslf_zero == 1u8 { 7u8 } else if so.do_write_chunk == 1u8 { 4u8 } else { 3u8 }
            } else if sc_in.phase == 4u8 {
                sc_out.phase == if to.cdata_done == 1u8 { 5u8 } else { 4u8 }
            } else if sc_in.phase == 5u8 {
                sc_out.phase == if to.p_cdcr_cr == 1u8 { 6u8 } else { 5u8 }
            } else if sc_in.phase == 6u8 {
                sc_out.phase == if to.cdlf_ok == 1u8 { 1u8 } else { 6u8 }
            } else if sc_in.phase == 7u8 {
                sc_out.phase == if to.p_trls_cr == 1u8 { 10u8 } else if to.p_trls_noncr == 1u8 { 8u8 } else { 7u8 }
            } else if sc_in.phase == 8u8 {
                sc_out.phase == if to.p_trl_cr == 1u8 { 9u8 } else { 8u8 }
            } else if sc_in.phase == 9u8 {
                sc_out.phase == if to.p_trllf_lf == 1u8 { 7u8 } else { 9u8 }
            } else if sc_in.phase == 10u8 {
                sc_out.phase == if to.trendlf_ok == 1u8 { 12u8 } else { 10u8 }
            } else {
                sc_out.phase == sc_in.phase
            }
        }),
    ensures
        sc_out.matches_state(
            spec_http_chunk_step(st_in, i, b, hdr_crlf_end, hdr_next_phase),
            post_offs,
            post_lens,
        ),
{
    reveal(HttpDeScalars::matches_state);
    reveal(spec_http_chunk_step);
    let out_st = spec_http_chunk_step(st_in, i, b, hdr_crlf_end, hdr_next_phase);
    if st_in.phase == 0u8 {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else if st_in.phase == 1u8 {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else if st_in.phase == 2u8 {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else if st_in.phase == 3u8 {
        if so.do_write_chunk == 1u8 {
            assert(post_offs =~= out_st.chunk_offs);
            assert(post_lens =~= out_st.chunk_lens);
        } else {
            assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        }
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else if st_in.phase == 4u8 {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else if st_in.phase == 5u8 {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else if st_in.phase == 6u8 {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else if st_in.phase == 7u8 {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else if st_in.phase == 8u8 {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else if st_in.phase == 9u8 {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else if st_in.phase == 10u8 {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    } else {
        assert(post_offs =~= out_st.chunk_offs && post_lens =~= out_st.chunk_lens);
        assert(sc_out.matches_state(out_st, post_offs, post_lens));
    }
}

#[inline(always)]
fn http_deframe_chunk_step(
    sc: &mut HttpDeScalars,
    chunk_offs: &mut [usize; MAX_HTTP_CHUNKS],
    chunk_lens: &mut [usize; MAX_HTTP_CHUNKS],
    i: usize,
    b: u8,
    active: u8,
    hdr_crlf_end: u8,
    hdr_next_phase: u8,
    Ghost(st_in): Ghost<SpecHttpState>,
)
    requires
        old(sc).wf(),
        i < MAX_HTTP_RESP_LEN,
        active <= 1u8,
        hdr_crlf_end <= 1u8,
        hdr_next_phase <= 13u8,
        hdr_crlf_end == 1u8 ==> (active == 1u8 && old(sc).phase == 0u8 && old(sc).chunk_err == 0u8 && old(sc).too_many_chunks == 0u8),
        active == 0u8 ==> hdr_crlf_end == 0u8,
        old(sc).found_hdr == 0u8 ==> (
            old(sc).phase == 0u8 && old(sc).chunk_err == 0u8 && old(sc).too_many_chunks == 0u8 && old(sc).chunk_done == 0u8
        ),
        old(sc).phase == 0u8 ==> (old(sc).chunk_err == 0u8 && old(sc).too_many_chunks == 0u8),
        (1u8 <= old(sc).phase && old(sc).phase <= 10u8) ==> (
            old(sc).chunk_err == 0u8 && old(sc).too_many_chunks == 0u8 && old(sc).chunk_done == 0u8 && old(sc).found_hdr == 1u8 && old(sc).hdr_end <= i
        ),
        old(sc).phase != 13u8 ==> (old(sc).chunk_err == 0u8 && old(sc).too_many_chunks == 0u8),
        old(sc).phase == 4u8 ==> (
            old(sc).chunk_rem >= 1 && old(sc).chunk_count >= 1
        ),
        forall|k: int| 0 <= k < MAX_HTTP_CHUNKS ==> (
            old(chunk_offs)@[k] <= MAX_HTTP_RESP_LEN && old(chunk_lens)@[k] <= MAX_HTTP_RESP_LEN
        ),
        old(sc).matches_state(st_in, old(chunk_offs)@, old(chunk_lens)@),
    ensures
        final(sc).wf(),
        final(sc).status_ok == old(sc).status_ok,
        final(sc).status_acc == old(sc).status_acc,
        forall|k: int| 0 <= k < MAX_HTTP_CHUNKS ==> (
            final(chunk_offs)@[k] <= MAX_HTTP_RESP_LEN && final(chunk_lens)@[k] <= MAX_HTTP_RESP_LEN
        ),
        active == 0u8 ==> (
            *final(sc) == *old(sc) && final(chunk_offs)@ == old(chunk_offs)@ && final(chunk_lens)@ == old(chunk_lens)@
        ),
        active == 1u8 ==> final(sc).matches_state(
            spec_http_chunk_step(st_in, i as int, b, hdr_crlf_end == 1u8, hdr_next_phase),
            final(chunk_offs)@,
            final(chunk_lens)@,
        ),
{
    let ghost sc_in = *sc;
    let ghost pre_offs = chunk_offs@;
    let ghost pre_lens = chunk_lens@;

    let so = http_deframe_chunk_size_open_ct(
        sc.phase, active, i, b, sc.cur_chunk_len, sc.hex_nonempty, sc.chunk_count,
        sc.body_total_len, sc.chunk_err, sc.too_many_chunks, chunk_offs, chunk_lens,
    );
    let to = http_deframe_chunk_trailer_ct(
        sc.phase, active, b, so.cur_chunk_len, so.hex_nonempty, sc.chunk_rem,
        so.chunk_err, sc.chunk_done, so.do_write_chunk,
    );
    let next_phase = http_deframe_select_next_phase_ct(
        sc.phase, active, hdr_crlf_end, hdr_next_phase, &so, &to,
    );

    sc.phase = next_phase;
    sc.cur_chunk_len = to.cur_chunk_len;
    sc.hex_nonempty = to.hex_nonempty;
    sc.chunk_rem = to.chunk_rem;
    sc.chunk_count = so.chunk_count;
    sc.body_total_len = so.body_total_len;
    sc.chunk_err = to.chunk_err;
    sc.too_many_chunks = so.too_many_chunks;
    sc.chunk_done = to.chunk_done;

    proof {
        if active == 1u8 {
            lemma_prove_chunk_step_matches(
                sc_in, *sc, pre_offs, pre_lens, chunk_offs@, chunk_lens@,
                i as int, b, hdr_crlf_end == 1u8, hdr_next_phase, so, to, st_in,
            );
        } else {
            assert(chunk_offs@ =~= pre_offs);
            assert(chunk_lens@ =~= pre_lens);
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_http_geom_ok(st: SpecHttpState, act_i: int, is_head_req: bool) -> bool {
    &&& 0 <= act_i <= MAX_HTTP_RESP_LEN
    &&& st.phase <= 13u8
    &&& st.status_acc <= 999u16
    &&& st.cl_tmp <= 0x3fff_ffffusize
    &&& st.content_length <= 0x3fff_ffffusize
    &&& st.cur_chunk_len <= MAX_HTTP_RESP_LEN
    &&& st.chunk_rem <= MAX_HTTP_RESP_LEN
    &&& st.chunk_count <= MAX_HTTP_CHUNKS
    &&& st.body_total_len <= MAX_HTTP_RESP_LEN
    &&& (st.te_state <= 18u8 || st.te_state == 255u8)
    &&& (st.cl_state <= 15u8 || st.cl_state == 255u8)
    &&& st.te_cm <= 8u8
    &&& st.hdr_end <= act_i
    &&& st.chunk_offs.len() == MAX_HTTP_CHUNKS
    &&& st.chunk_lens.len() == MAX_HTTP_CHUNKS
    &&& forall|k: int| 0 <= k < MAX_HTTP_CHUNKS ==> (
        st.chunk_offs[k] <= MAX_HTTP_RESP_LEN && st.chunk_lens[k] <= MAX_HTTP_RESP_LEN
    )
    &&& (!st.found_hdr ==> (
        st.phase == 0u8 && !st.chunk_err && !st.too_many_chunks && !st.chunk_done && st.body_total_len == 0 && st.chunk_count == 0
    ))
    &&& (st.phase == 0u8 ==> (
        !st.found_hdr && !st.chunk_err && !st.too_many_chunks && !st.chunk_done && st.body_total_len == 0 && st.chunk_count == 0
    ))
    &&& (1u8 <= st.phase && st.phase <= 10u8 ==> (
        !st.chunk_err && !st.too_many_chunks && !st.chunk_done && st.found_hdr && st.is_chunked && st.hdr_end <= act_i
    ))
    &&& (st.phase != 13u8 ==> (!st.chunk_err && !st.too_many_chunks))
    &&& (st.found_hdr && (!st.status_ok || is_head_req || st.status_acc == 204u16 || st.status_acc == 304u16) ==> (
        (st.phase == 12u8 || st.phase == 13u8) && st.chunk_count == 0 && st.body_total_len == 0
    ))
    &&& (!st.is_chunked ==> (
        st.chunk_count == 0 && st.body_total_len == 0 && st.phase != 4u8 && !st.chunk_done
    ))
    &&& (st.phase != 4u8 ==> st.body_total_len <= act_i)
    &&& (st.phase == 4u8 ==> (
        st.chunk_count >= 1
        && st.chunk_rem >= 1
        && st.body_total_len >= st.chunk_rem
        && st.body_total_len - st.chunk_rem <= act_i
        && st.chunk_offs[st.chunk_count - 1] >= st.hdr_end
        && st.chunk_offs[st.chunk_count - 1] + st.chunk_lens[st.chunk_count - 1] == act_i + st.chunk_rem
    ))
    &&& (st.chunk_done ==> (
        st.phase == 12u8 && st.found_hdr && st.is_chunked && !st.chunk_err && !st.too_many_chunks
    ))
    &&& forall|c: int| 0 <= c < (if st.phase == 4u8 { st.chunk_count - 1 } else { st.chunk_count as int }) ==> (
        st.hdr_end <= st.chunk_offs[c] && st.chunk_offs[c] + st.chunk_lens[c] <= act_i
    )
    &&& st.body_total_len == spec_sum_chunk_lens(st.chunk_lens, st.chunk_count as int)
    &&& (st.in_status_line ==> !st.empty_line_cr)
    &&& (act_i <= 9 ==> st.status_acc == 0u16)
    &&& (act_i == 10 ==> st.status_acc <= 900u16)
    &&& (act_i == 11 ==> st.status_acc <= 990u16)
    &&& (act_i <= 12 && st.status_ok ==> (st.in_status_line && !st.empty_line_cr && !st.found_hdr))
    &&& (act_i != 8 && act_i <= 12 && st.status_ok ==> !st.prev_was_cr)
    &&& (act_i <= 13 && st.status_ok ==> (st.in_status_line && !st.empty_line_cr && !st.found_hdr))
    &&& (act_i <= 14 && st.status_ok ==> (!st.empty_line_cr && !st.found_hdr))
    &&& (act_i <= 15 && st.status_ok ==> !st.found_hdr)
    &&& (st.found_hdr && st.status_ok ==> st.hdr_end >= 16)
}

proof fn lemma_chunk_step_at_phase0(
    st_h: SpecHttpState,
    pos: int,
    b: u8,
    ev: bool,
    next_p: u8,
)
    requires
        st_h.phase == 0u8,
    ensures
        spec_http_chunk_step(st_h, pos, b, ev, next_p)
            == (if ev { SpecHttpState { phase: next_p, ..st_h } } else { st_h }),
{
    reveal(spec_http_chunk_step);
}

#[verifier::opaque]
spec fn spec_hdr_phase0_reqs(st: SpecHttpState, pos: int, b: u8) -> bool {
    &&& 0 <= pos < MAX_HTTP_RESP_LEN
    &&& st.phase == 0u8 && !st.found_hdr && st.hdr_end <= pos
    &&& st.status_acc <= 999u16
    &&& st.cl_tmp <= 0x3fff_ffffusize && st.content_length <= 0x3fff_ffffusize
    &&& (st.te_state <= 18u8 || st.te_state == 255u8) && (st.cl_state <= 15u8 || st.cl_state == 255u8) && st.te_cm <= 8u8
    &&& st.in_status_line ==> !st.empty_line_cr
    &&& pos < 7 && st.status_ok ==> b == spec_http1_lit()[pos]
    &&& pos == 8 && st.status_ok ==> b == 0x20u8
    &&& pos == 9 && st.status_ok ==> (0x31u8 <= b && b <= 0x39u8)
    &&& pos == 10 && st.status_ok ==> (0x30u8 <= b && b <= 0x39u8)
    &&& pos == 11 && st.status_ok ==> (0x30u8 <= b && b <= 0x39u8)
    &&& pos <= 12 && st.status_ok ==> (st.in_status_line && !st.empty_line_cr)
    &&& pos != 8 && pos <= 12 && st.status_ok ==> !st.prev_was_cr
    &&& pos <= 13 && st.status_ok ==> (st.in_status_line && !st.empty_line_cr)
    &&& pos <= 14 && st.status_ok ==> !st.empty_line_cr
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn lemma_hdr_step_phase0_facts(
    st: SpecHttpState,
    pos: int,
    b: u8,
    is_head_req: bool,
)
    requires
        spec_hdr_phase0_reqs(st, pos, b),
    ensures
        spec_http_hdr_step(st, pos, b, is_head_req).0.phase == 0u8,
        spec_http_hdr_step(st, pos, b, is_head_req).0.status_ok == st.status_ok,
        spec_http_hdr_step(st, pos, b, is_head_req).0.status_acc == st.status_acc,
        spec_http_hdr_step(st, pos, b, is_head_req).0.is_chunked == spec_http_hdr_step(st, pos, b, is_head_req).0.is_chunked,
        spec_http_hdr_step(st, pos, b, is_head_req).0.cl_tmp <= 0x3fff_ffffusize,
        spec_http_hdr_step(st, pos, b, is_head_req).0.content_length <= 0x3fff_ffffusize,
        (spec_http_hdr_step(st, pos, b, is_head_req).0.te_state <= 18u8 || spec_http_hdr_step(st, pos, b, is_head_req).0.te_state == 255u8),
        (spec_http_hdr_step(st, pos, b, is_head_req).0.cl_state <= 15u8 || spec_http_hdr_step(st, pos, b, is_head_req).0.cl_state == 255u8),
        spec_http_hdr_step(st, pos, b, is_head_req).0.te_cm <= 8u8,
        spec_http_hdr_step(st, pos, b, is_head_req).0.hdr_end <= pos + 1,
        spec_http_hdr_step(st, pos, b, is_head_req).0.found_hdr <==> spec_http_hdr_step(st, pos, b, is_head_req).1,
        spec_http_hdr_step(st, pos, b, is_head_req).1 ==> (
            spec_http_hdr_step(st, pos, b, is_head_req).0.hdr_end == pos + 1
            && 1u8 <= spec_http_hdr_step(st, pos, b, is_head_req).2
            && spec_http_hdr_step(st, pos, b, is_head_req).2 <= 13u8
            && (1u8 <= spec_http_hdr_step(st, pos, b, is_head_req).2 && spec_http_hdr_step(st, pos, b, is_head_req).2 <= 10u8 ==> spec_http_hdr_step(st, pos, b, is_head_req).0.is_chunked)
            && (spec_http_hdr_step(st, pos, b, is_head_req).2 != 4u8)
            && ((!st.status_ok || is_head_req || st.status_acc == 204u16 || st.status_acc == 304u16) ==> (
                spec_http_hdr_step(st, pos, b, is_head_req).2 == 12u8 || spec_http_hdr_step(st, pos, b, is_head_req).2 == 13u8
            ))
        ),
        spec_http_hdr_step(st, pos, b, is_head_req).0.cur_chunk_len == st.cur_chunk_len,
        spec_http_hdr_step(st, pos, b, is_head_req).0.hex_nonempty == st.hex_nonempty,
        spec_http_hdr_step(st, pos, b, is_head_req).0.chunk_rem == st.chunk_rem,
        spec_http_hdr_step(st, pos, b, is_head_req).0.chunk_count == st.chunk_count,
        spec_http_hdr_step(st, pos, b, is_head_req).0.chunk_offs == st.chunk_offs,
        spec_http_hdr_step(st, pos, b, is_head_req).0.chunk_lens == st.chunk_lens,
        spec_http_hdr_step(st, pos, b, is_head_req).0.body_total_len == st.body_total_len,
        spec_http_hdr_step(st, pos, b, is_head_req).0.chunk_err == st.chunk_err,
        spec_http_hdr_step(st, pos, b, is_head_req).0.too_many_chunks == st.too_many_chunks,
        spec_http_hdr_step(st, pos, b, is_head_req).0.chunk_done == st.chunk_done,
        spec_http_hdr_step(st, pos, b, is_head_req).0.in_status_line ==> !spec_http_hdr_step(st, pos, b, is_head_req).0.empty_line_cr,
        ((pos + 1) <= 12 && spec_http_hdr_step(st, pos, b, is_head_req).0.status_ok ==> (spec_http_hdr_step(st, pos, b, is_head_req).0.in_status_line && !spec_http_hdr_step(st, pos, b, is_head_req).0.empty_line_cr && !spec_http_hdr_step(st, pos, b, is_head_req).0.found_hdr)),
        ((pos + 1) != 8 && (pos + 1) <= 12 && spec_http_hdr_step(st, pos, b, is_head_req).0.status_ok ==> !spec_http_hdr_step(st, pos, b, is_head_req).0.prev_was_cr),
        ((pos + 1) <= 13 && spec_http_hdr_step(st, pos, b, is_head_req).0.status_ok ==> (spec_http_hdr_step(st, pos, b, is_head_req).0.in_status_line && !spec_http_hdr_step(st, pos, b, is_head_req).0.empty_line_cr && !spec_http_hdr_step(st, pos, b, is_head_req).0.found_hdr)),
        ((pos + 1) <= 14 && spec_http_hdr_step(st, pos, b, is_head_req).0.status_ok ==> (!spec_http_hdr_step(st, pos, b, is_head_req).0.empty_line_cr && !spec_http_hdr_step(st, pos, b, is_head_req).0.found_hdr)),
        ((pos + 1) <= 15 && spec_http_hdr_step(st, pos, b, is_head_req).0.status_ok ==> !spec_http_hdr_step(st, pos, b, is_head_req).0.found_hdr),
        (spec_http_hdr_step(st, pos, b, is_head_req).0.found_hdr && spec_http_hdr_step(st, pos, b, is_head_req).0.status_ok ==> spec_http_hdr_step(st, pos, b, is_head_req).0.hdr_end >= 16),
{
    reveal(spec_hdr_phase0_reqs);
    reveal(spec_http_hdr_step);
    lemma_spec_http_char_bounds(b, st.te_state, st.cl_state, st.te_cm);
    lemma_spec_http_char_bounds(spec_ascii_to_lower(b), st.te_state, st.cl_state, st.te_cm);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_status_step_facts_for_hdr(
    st: SpecHttpState,
    pos: int,
    b: u8,
) -> (st_s: SpecHttpState)
    requires
        0 <= pos < MAX_HTTP_RESP_LEN,
        st.phase == 0u8 && !st.found_hdr && st.hdr_end <= pos,
        st.status_acc <= 999u16,
        st.cl_tmp <= 0x3fff_ffffusize && st.content_length <= 0x3fff_ffffusize,
        (st.te_state <= 18u8 || st.te_state == 255u8) && (st.cl_state <= 15u8 || st.cl_state == 255u8) && st.te_cm <= 8u8,
        st.in_status_line ==> !st.empty_line_cr,
        (pos <= 9 ==> st.status_acc == 0u16),
        (pos == 10 ==> st.status_acc <= 900u16),
        (pos == 11 ==> st.status_acc <= 990u16),
        pos <= 12 && st.status_ok ==> (st.in_status_line && !st.empty_line_cr),
        pos != 8 && pos <= 12 && st.status_ok ==> !st.prev_was_cr,
        pos <= 13 && st.status_ok ==> (st.in_status_line && !st.empty_line_cr),
        pos <= 14 && st.status_ok ==> !st.empty_line_cr,
    ensures
        ({
            let (ok1, acc1) = spec_http_status_step(st.status_ok, st.status_acc, pos, b);
            &&& st_s == spec_http_with_status(st, pos, b)
            &&& st_s == (SpecHttpState { status_ok: ok1, status_acc: acc1, ..st })
            &&& st_s.status_ok ==> st.status_ok
            &&& st_s.status_acc <= 999u16
            &&& ((pos + 1) <= 9 ==> st_s.status_acc == 0u16)
            &&& ((pos + 1) == 10 ==> st_s.status_acc <= 900u16)
            &&& ((pos + 1) == 11 ==> st_s.status_acc <= 990u16)
            &&& spec_hdr_phase0_reqs(st_s, pos, b)
        }),
{
    reveal(spec_hdr_phase0_reqs);
    reveal(spec_http_with_status);
    let (ok1, acc1) = spec_http_status_step(st.status_ok, st.status_acc, pos, b);
    SpecHttpState { status_ok: ok1, status_acc: acc1, ..st }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn lemma_phase0_step_summary(
    st: SpecHttpState,
    pos: int,
    b: u8,
    is_head_req: bool,
)
    requires
        0 <= pos < MAX_HTTP_RESP_LEN,
        st.phase == 0u8 && !st.found_hdr && st.hdr_end <= pos,
        !st.chunk_err && !st.too_many_chunks && !st.chunk_done && st.body_total_len == 0 && st.chunk_count == 0,
        st.cur_chunk_len <= MAX_HTTP_RESP_LEN && st.chunk_rem <= MAX_HTTP_RESP_LEN,
        st.status_acc <= 999u16,
        (pos <= 9 ==> st.status_acc == 0u16) && (pos == 10 ==> st.status_acc <= 900u16) && (pos == 11 ==> st.status_acc <= 990u16),
        st.cl_tmp <= 0x3fff_ffffusize && st.content_length <= 0x3fff_ffffusize,
        (st.te_state <= 18u8 || st.te_state == 255u8) && (st.cl_state <= 15u8 || st.cl_state == 255u8) && st.te_cm <= 8u8,
        st.in_status_line ==> !st.empty_line_cr,
        pos <= 12 && st.status_ok ==> (st.in_status_line && !st.empty_line_cr),
        pos != 8 && pos <= 12 && st.status_ok ==> !st.prev_was_cr,
        pos <= 13 && st.status_ok ==> (st.in_status_line && !st.empty_line_cr),
        pos <= 14 && st.status_ok ==> !st.empty_line_cr,
    ensures
        ({
            let out = spec_http_step(st, pos, b, is_head_req);
            &&& out.phase <= 13u8
            &&& out.status_acc <= 999u16
            &&& out.cl_tmp <= 0x3fff_ffffusize
            &&& out.content_length <= 0x3fff_ffffusize
            &&& out.cur_chunk_len == st.cur_chunk_len && out.chunk_rem == st.chunk_rem
            &&& out.chunk_count == 0 && out.body_total_len == 0
            &&& (out.te_state <= 18u8 || out.te_state == 255u8)
            &&& (out.cl_state <= 15u8 || out.cl_state == 255u8)
            &&& out.te_cm <= 8u8
            &&& out.hdr_end <= pos + 1
            &&& out.chunk_offs == st.chunk_offs
            &&& out.chunk_lens == st.chunk_lens
            &&& (!out.found_hdr ==> out.phase == 0u8)
            &&& (out.phase == 0u8 ==> !out.found_hdr)
            &&& (1u8 <= out.phase && out.phase <= 10u8 ==> (out.found_hdr && out.is_chunked && out.hdr_end <= pos + 1))
            &&& !out.chunk_err && !out.too_many_chunks && !out.chunk_done
            &&& (out.found_hdr && (!out.status_ok || is_head_req || out.status_acc == 204u16 || out.status_acc == 304u16) ==> (
                out.phase == 12u8 || out.phase == 13u8
            ))
            &&& out.phase != 4u8
            &&& (out.in_status_line ==> !out.empty_line_cr)
            &&& ((pos + 1) <= 9 ==> out.status_acc == 0u16)
            &&& ((pos + 1) == 10 ==> out.status_acc <= 900u16)
            &&& ((pos + 1) == 11 ==> out.status_acc <= 990u16)
            &&& ((pos + 1) <= 12 && out.status_ok ==> (out.in_status_line && !out.empty_line_cr && !out.found_hdr))
            &&& ((pos + 1) != 8 && (pos + 1) <= 12 && out.status_ok ==> !out.prev_was_cr)
            &&& ((pos + 1) <= 13 && out.status_ok ==> (out.in_status_line && !out.empty_line_cr && !out.found_hdr))
            &&& ((pos + 1) <= 14 && out.status_ok ==> (!out.empty_line_cr && !out.found_hdr))
            &&& ((pos + 1) <= 15 && out.status_ok ==> !out.found_hdr)
            &&& (out.found_hdr && out.status_ok ==> out.hdr_end >= 16)
        }),
{
    let st_s = lemma_status_step_facts_for_hdr(st, pos, b);
    lemma_hdr_step_phase0_facts(st_s, pos, b, is_head_req);
    let (st_h, ev, next_p) = spec_http_hdr_step(st_s, pos, b, is_head_req);
    lemma_chunk_step_at_phase0(st_h, pos, b, ev, next_p);
    assert(spec_http_step(st, pos, b, is_head_req) == spec_http_chunk_step(st_h, pos, b, ev, next_p)) by {
        reveal(spec_http_step);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn lemma_spec_http_step_geom_phase0(
    st: SpecHttpState,
    pos: int,
    b: u8,
    is_head_req: bool,
)
    requires
        0 <= pos < MAX_HTTP_RESP_LEN,
        st.phase == 0u8,
        spec_http_geom_ok(st, pos, is_head_req),
    ensures
        spec_http_geom_ok(spec_http_step(st, pos, b, is_head_req), pos + 1, is_head_req),
{
    reveal(spec_http_geom_ok);
    lemma_phase0_step_summary(st, pos, b, is_head_req);
    let out = spec_http_step(st, pos, b, is_head_req);
    assert(out.chunk_offs == st.chunk_offs && out.chunk_lens == st.chunk_lens);
    assert(spec_sum_chunk_lens(out.chunk_lens, 0) == 0);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn lemma_spec_http_step_geom_chunk(
    st: SpecHttpState,
    pos: int,
    b: u8,
    is_head_req: bool,
)
    requires
        0 <= pos < MAX_HTTP_RESP_LEN,
        st.phase != 0u8,
        spec_http_geom_ok(st, pos, is_head_req),
    ensures
        spec_http_geom_ok(spec_http_step(st, pos, b, is_head_req), pos + 1, is_head_req),
{
    reveal(spec_http_geom_ok);
    reveal(spec_http_with_status);
    reveal(spec_http_step);
    reveal(spec_http_hdr_step);
    reveal(spec_http_chunk_step);
    let (ok1, acc1) = spec_http_status_step(st.status_ok, st.status_acc, pos, b);
    let st_s = SpecHttpState { status_ok: ok1, status_acc: acc1, ..st };
    let (st_h, ev, next_p) = spec_http_hdr_step(st_s, pos, b, is_head_req);
    let out = spec_http_chunk_step(st_h, pos, b, ev, next_p);
    if st.phase == 3u8 && b == 0x0au8 && st.cur_chunk_len > 0 && st.chunk_count < MAX_HTTP_CHUNKS
        && st.cur_chunk_len <= MAX_HTTP_RESP_LEN - st.body_total_len
    {
        lemma_sum_chunk_lens_ext(st.chunk_lens, out.chunk_lens, st.chunk_count as int);
    }
}

proof fn lemma_spec_http_step_geom(
    st: SpecHttpState,
    pos: int,
    b: u8,
    is_head_req: bool,
)
    requires
        0 <= pos < MAX_HTTP_RESP_LEN,
        spec_http_geom_ok(st, pos, is_head_req),
    ensures
        spec_http_geom_ok(spec_http_step(st, pos, b, is_head_req), pos + 1, is_head_req),
{
    if st.phase == 0u8 {
        lemma_spec_http_step_geom_phase0(st, pos, b, is_head_req);
    } else {
        lemma_spec_http_step_geom_chunk(st, pos, b, is_head_req);
    }
}

proof fn lemma_reveal_geom_bounds(st: SpecHttpState, act_i: int, is_head_req: bool)
    requires
        spec_http_geom_ok(st, act_i, is_head_req),
    ensures
        st.phase <= 13u8,
        st.status_acc <= 999u16,
        st.cl_tmp <= 0x3fff_ffffusize,
        st.content_length <= 0x3fff_ffffusize,
        st.cur_chunk_len <= MAX_HTTP_RESP_LEN,
        st.chunk_rem <= MAX_HTTP_RESP_LEN,
        st.chunk_count <= MAX_HTTP_CHUNKS,
        st.body_total_len <= MAX_HTTP_RESP_LEN,
        (st.te_state <= 18u8 || st.te_state == 255u8),
        (st.cl_state <= 15u8 || st.cl_state == 255u8),
        st.te_cm <= 8u8,
        st.hdr_end <= act_i,
        (!st.found_hdr ==> (!st.chunk_err && !st.too_many_chunks && st.phase == 0u8 && !st.chunk_done)),
        (st.phase == 0u8 ==> (!st.found_hdr && !st.chunk_err && !st.too_many_chunks && !st.chunk_done)),
        (1u8 <= st.phase && st.phase <= 10u8 ==> (!st.chunk_err && !st.too_many_chunks && !st.chunk_done && st.found_hdr && st.hdr_end <= act_i)),
        (st.phase != 13u8 ==> (!st.chunk_err && !st.too_many_chunks)),
        (st.phase == 4u8 ==> (st.chunk_rem >= 1 && st.chunk_count >= 1)),
        (act_i <= 9 ==> st.status_acc == 0u16),
        (act_i == 10 ==> st.status_acc <= 900u16),
        (act_i == 11 ==> st.status_acc <= 990u16),
{
    reveal(spec_http_geom_ok);
}

proof fn lemma_reveal_for_status_chunk(
    sc: HttpDeScalars,
    st: SpecHttpState,
    offs: Seq<usize>,
    lens: Seq<usize>,
)
    requires
        sc.matches_state(st, offs, lens),
    ensures
        st.phase == sc.phase,
        (sc.status_ok == 1u8) == st.status_ok,
        sc.status_acc == st.status_acc,
        (sc.found_hdr == 1u8) == st.found_hdr,
        sc.hdr_end == st.hdr_end,
        (sc.chunk_err == 1u8) == st.chunk_err,
        (sc.too_many_chunks == 1u8) == st.too_many_chunks,
        (sc.chunk_done == 1u8) == st.chunk_done,
        sc.chunk_rem == st.chunk_rem,
        sc.chunk_count == st.chunk_count,
{
    reveal(HttpDeScalars::matches_state);
}

proof fn lemma_status_step_matches(
    sc_pre: HttpDeScalars,
    sc_after: HttpDeScalars,
    offs: Seq<usize>,
    lens: Seq<usize>,
    st_in: SpecHttpState,
) -> (st_s: SpecHttpState)
    requires
        sc_pre.matches_state(st_in, offs, lens),
        sc_after == (HttpDeScalars {
            status_ok: sc_after.status_ok,
            status_acc: sc_after.status_acc,
            ..sc_pre
        }),
    ensures
        st_s == (SpecHttpState {
            status_ok: sc_after.status_ok == 1u8,
            status_acc: sc_after.status_acc,
            ..st_in
        }),
        sc_after.matches_state(st_s, offs, lens),
{
    reveal(HttpDeScalars::matches_state);
    SpecHttpState {
        status_ok: sc_after.status_ok == 1u8,
        status_acc: sc_after.status_acc,
        ..st_in
    }
}

#[verifier::opaque]
pub open spec fn spec_status_prefix_ok(
    active_resp: Seq<u8>,
    act_i: int,
    status_ok: bool,
    status_acc: u16,
) -> bool {
    &&& (status_ok <==> (
        (act_i < 1 || active_resp[0] == 0x48u8)
        && (act_i < 2 || active_resp[1] == 0x54u8)
        && (act_i < 3 || active_resp[2] == 0x54u8)
        && (act_i < 4 || active_resp[3] == 0x50u8)
        && (act_i < 5 || active_resp[4] == 0x2fu8)
        && (act_i < 6 || active_resp[5] == 0x31u8)
        && (act_i < 7 || active_resp[6] == 0x2eu8)
        && (act_i < 8 || active_resp[7] == 0x30u8 || active_resp[7] == 0x31u8)
        && (act_i < 9 || active_resp[8] == 0x20u8)
        && (act_i < 10 || (0x31u8 <= active_resp[9] && active_resp[9] <= 0x39u8))
        && (act_i < 11 || (0x30u8 <= active_resp[10] && active_resp[10] <= 0x39u8))
        && (act_i < 12 || (0x30u8 <= active_resp[11] && active_resp[11] <= 0x39u8))
        && (act_i < 13 || active_resp[12] == 0x20u8 || active_resp[12] == 0x0du8)
    ))
    &&& ((act_i == 10 && status_ok) ==> (
        status_acc == ((active_resp[9] - 0x30u8) as int) * 100
    ))
    &&& ((act_i == 11 && status_ok) ==> (
        status_acc == (((active_resp[9] - 0x30u8) as int) * 100
            + ((active_resp[10] - 0x30u8) as int) * 10)
    ))
    &&& ((act_i >= 12 && status_ok) ==> (
        status_acc == (((active_resp[9] - 0x30u8) as int) * 100
            + ((active_resp[10] - 0x30u8) as int) * 10
            + ((active_resp[11] - 0x30u8) as int))
    ))
}

proof fn lemma_status_prefix_step(
    active_resp: Seq<u8>,
    i: int,
    b: u8,
    status_ok0: bool,
    status_acc0: u16,
    status_ok1: bool,
    status_acc1: u16,
)
    requires
        0 <= i < active_resp.len(),
        b == active_resp[i],
        i <= 9 ==> status_acc0 == 0u16,
        i == 10 ==> status_acc0 <= 900u16,
        i == 11 ==> status_acc0 <= 990u16,
        spec_status_prefix_ok(active_resp, i, status_ok0, status_acc0),
        (status_ok1, status_acc1) == spec_http_status_step(status_ok0, status_acc0, i, b),
    ensures
        spec_status_prefix_ok(active_resp, i + 1, status_ok1, status_acc1),
{
    reveal(spec_status_prefix_ok);
}

proof fn lemma_fold_spec_http_step(
    st: SpecHttpState,
    st_s: SpecHttpState,
    pos: int,
    b: u8,
    ok1: bool,
    acc1: u16,
    is_head_req: bool,
    hdr_end_ev: bool,
    hdr_next_phase: u8,
)
    requires
        (ok1, acc1) == spec_http_status_step(st.status_ok, st.status_acc, pos, b),
        st_s == (SpecHttpState { status_ok: ok1, status_acc: acc1, ..st }),
        ({
            let (st_h, ev, next_p) = spec_http_hdr_step(st_s, pos, b, is_head_req);
            hdr_end_ev == ev && (ev ==> hdr_next_phase == next_p)
        }),
    ensures
        ({
            let (st_h, _, _) = spec_http_hdr_step(st_s, pos, b, is_head_req);
            spec_http_chunk_step(st_h, pos, b, hdr_end_ev, hdr_next_phase) == spec_http_step(st, pos, b, is_head_req)
        }),
{
    reveal(spec_http_with_status);
    reveal(spec_http_step);
    reveal(spec_http_chunk_step);
}

proof fn lemma_spec_http_run_snoc(resp: Seq<u8>, i: int, is_head_req: bool)
    requires
        0 <= i < resp.len(),
    ensures
        spec_http_run(resp.subrange(0, i + 1), is_head_req)
            == spec_http_step(spec_http_run(resp.subrange(0, i), is_head_req), i, resp[i], is_head_req),
{
    let cur_slice = resp.subrange(0, i + 1);
    assert(cur_slice.subrange(0, i) =~= resp.subrange(0, i));
}

#[verifier::rlimit(30)]
#[inline(always)]
fn http_deframe_finalize_ct(
    sc: &HttpDeScalars,
    mut chunk_offs: [usize; MAX_HTTP_CHUNKS],
    mut chunk_lens: [usize; MAX_HTTP_CHUNKS],
    secret_len: usize,
    head_flag: u8,
    Ghost(active_resp): Ghost<Seq<u8>>,
    Ghost(st): Ghost<SpecHttpState>,
    Ghost(is_head_req): Ghost<bool>,
) -> (desc: HttpFramingDesc)
    requires
        secret_len <= MAX_HTTP_RESP_LEN,
        head_flag <= 1u8,
        (head_flag == 1u8) == is_head_req,
        active_resp.len() == secret_len,
        sc.wf(),
        sc.matches_state(st, chunk_offs@, chunk_lens@),
        spec_http_geom_ok(st, secret_len as int, is_head_req),
        spec_status_prefix_ok(active_resp, secret_len as int, sc.status_ok == 1u8, sc.status_acc),
    ensures
        desc.matches_spec(spec_http_finalize(st, secret_len as int, is_head_req)),
        desc.status_code == spec_http_status_code(active_resp),
        desc.chunk_count <= MAX_HTTP_CHUNKS,
        desc.hdr_end <= secret_len,
        desc.body_total_len <= secret_len,
        desc.complete ==> desc.valid && 200 <= desc.status_code <= 999 && desc.hdr_end >= 16,
        desc.complete ==> forall|c: int| 0 <= c < desc.chunk_count ==> {
            &&& desc.hdr_end <= desc.chunk_offs@[c]
            &&& desc.chunk_offs@[c] + desc.chunk_lens@[c] <= secret_len
        },
        desc.complete ==> spec_sum_chunk_lens(desc.chunk_lens@, desc.chunk_count as int) == desc.body_total_len,
{
    proof {
        reveal(spec_http_geom_ok);
        reveal(spec_http_finalize);
        reveal(spec_status_prefix_ok);
        reveal(HttpDeScalars::matches_state);
    }

    let len_ge_12 = ct_not1(ct_lt_usize(secret_len, 12));
    let final_status_ok = ct_and1(sc.status_ok, len_ge_12);
    let status_val = ct_select_u16(0u16, sc.status_acc, final_status_ok);
    let status_ge_200 = ct_and1(final_status_ok, ct_not1(ct_lt_u16(status_val, 200u16)));
    let head_or_nodata = ct_or1(
        head_flag,
        ct_or1(ct_eq_u16(status_val, 204u16), ct_eq_u16(status_val, 304u16)),
    );

    let secret_ge_hdr = ct_not1(ct_lt_usize(secret_len, sc.hdr_end));
    let safe_hdr = ct_select_usize(0, sc.hdr_end, secret_ge_hdr);
    let avail_body = ct_select_usize(0, secret_len - safe_hdr, secret_ge_hdr);
    let cl_le_max = ct_lt_usize(sc.content_length, MAX_HTTP_RESP_LEN + 1);
    let cl_clamped = ct_select_usize(MAX_HTTP_RESP_LEN + 1, sc.content_length, cl_le_max);
    let raw_len_ok = ct_and1(
        ct_and1(ct_and1(sc.found_hdr, status_ge_200), ct_and1(ct_not1(head_or_nodata), ct_and1(ct_not1(sc.is_chunked), ct_not1(sc.first_te_done)))),
        ct_and1(
            ct_and1(ct_not1(sc.te_bad), ct_and1(sc.has_cl, ct_not1(sc.cl_bad))),
            ct_and1(cl_le_max, ct_not1(ct_lt_usize(avail_body, cl_clamped))),
        ),
    );
    let raw_nonzero = ct_not1(ct_eq_usize(cl_clamped, 0));
    let ghost pre_raw_lens = chunk_lens@;
    chunk_offs[0] = ct_select_usize(chunk_offs[0], sc.hdr_end, raw_len_ok);
    chunk_lens[0] = ct_select_usize(chunk_lens[0], sc.content_length, raw_len_ok);
    let cc_cand = ct_select_usize(sc.chunk_count, raw_nonzero as usize, raw_len_ok);
    let bt_cand = ct_select_usize(sc.body_total_len, sc.content_length, raw_len_ok);

    let te_cl_conflict = ct_and1(sc.first_te_done, sc.first_cl_done);
    let bad_status = ct_and1(ct_or1(len_ge_12, sc.found_hdr), ct_not1(status_ge_200));
    let bad_cl = ct_and1(sc.found_hdr, sc.cl_bad);
    let bad_te = ct_and1(sc.found_hdr, ct_or1(sc.te_bad, te_cl_conflict));
    let valid_bit = ct_and1(
        ct_and1(ct_not1(bad_status), ct_not1(bad_cl)),
        ct_and1(
            ct_and1(ct_not1(bad_te), ct_not1(sc.missing_framing)),
            ct_and1(ct_not1(sc.chunk_err), ct_not1(sc.too_many_chunks)),
        ),
    );
    let body_complete = ct_or1(
        head_or_nodata,
        ct_or1(ct_and1(sc.is_chunked, sc.chunk_done), raw_len_ok),
    );
    let complete_bit = ct_and1(ct_and1(sc.found_hdr, status_ge_200), ct_and1(valid_bit, body_complete));

    let out_chunk_count = ct_select_usize(0, cc_cand, complete_bit);
    let out_body_total_len = ct_select_usize(0, bt_cand, complete_bit);

    proof {
        let sp = spec_http_finalize(st, secret_len as int, is_head_req);
        assert(chunk_offs@ =~= sp.chunk_offs);
        assert(chunk_lens@ =~= sp.chunk_lens);
        if complete_bit == 1u8 {
            if head_or_nodata == 1u8 {
                assert(raw_len_ok == 0u8);
                assert(out_chunk_count == 0);
                assert(out_body_total_len == 0);
                assert(spec_sum_chunk_lens(chunk_lens@, 0) == 0);
            } else if raw_len_ok == 1u8 {
                assert(avail_body == secret_len - sc.hdr_end);
                assert(sc.content_length <= avail_body);
                assert(out_body_total_len <= secret_len);
                assert(spec_sum_chunk_lens(chunk_lens@, 0) == 0);
                if sc.content_length == 0 {
                    assert(out_chunk_count == 0);
                } else {
                    assert(out_chunk_count == 1);
                    assert(chunk_offs@[0] == sc.hdr_end);
                    assert(chunk_lens@[0] == sc.content_length);
                }
                assert(spec_sum_chunk_lens(chunk_lens@, out_chunk_count as int) == out_body_total_len);
            } else {
                assert(st.phase == 12u8 && st.phase != 4u8);
                assert(chunk_lens@ =~= pre_raw_lens);
                assert(out_body_total_len <= secret_len);
            }
        } else {
            assert(out_body_total_len == 0);
        }
    }

    HttpFramingDesc {
        valid: valid_bit != 0,
        complete: complete_bit != 0,
        is_chunked: sc.is_chunked != 0,
        has_content_length: sc.has_cl != 0,
        status_code: status_val,
        _pad: [
            uws_tls::aead::ct_barrier_u8(0),
            uws_tls::aead::ct_barrier_u8(0),
        ],
        hdr_end: ct_select_usize(0, sc.hdr_end, sc.found_hdr),
        content_length: sc.content_length,
        chunk_count: out_chunk_count,
        chunk_offs,
        chunk_lens,
        body_total_len: out_body_total_len,
    }
}

/// Branchlessly parse HTTP/1.x status code, headers (`Transfer-Encoding: chunked` / `Content-Length`),
/// and chunk descriptors over secret length `secret_len <= resp.len()`.
/// Leaves no secret-dependent branches or memory accesses; only the fixed descriptor is returned.
#[inline(never)]
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
pub fn http_deframe_ct(
    resp: &[u8],
    secret_len: usize,
    is_head_req: bool,
) -> (desc: HttpFramingDesc)
    requires
        resp@.len() <= MAX_HTTP_RESP_LEN,
        secret_len <= resp@.len(),
    ensures
        desc.matches_spec(spec_http_deframe(resp@.subrange(0, secret_len as int), is_head_req)),
        desc.status_code == spec_http_status_code(resp@.subrange(0, secret_len as int)),
        desc.chunk_count <= MAX_HTTP_CHUNKS,
        desc.hdr_end <= secret_len,
        desc.body_total_len <= secret_len,
        desc.complete ==> desc.valid && 200 <= desc.status_code <= 999 && desc.hdr_end >= 16,
        desc.complete ==> forall|c: int| 0 <= c < desc.chunk_count ==> {
            &&& desc.hdr_end <= desc.chunk_offs@[c]
            &&& desc.chunk_offs@[c] + desc.chunk_lens@[c] <= secret_len
        },
        desc.complete ==> spec_sum_chunk_lens(desc.chunk_lens@, desc.chunk_count as int) == desc.body_total_len,
{
    let n = resp.len();
    let head_flag: u8 = if is_head_req { 1u8 } else { 0u8 };

    let mut sc = HttpDeScalars {
        phase: 0u8,
        status_ok: 1u8,
        status_acc: 0u16,
        in_status_line: 1u8,
        at_line_start: 0u8,
        empty_line_cr: 0u8,
        prev_was_cr: 0u8,
        found_hdr: 0u8,
        hdr_end: 0usize,
        te_state: 0u8,
        cl_state: 0u8,
        te_cm: 0u8,
        te_found_line: 0u8,
        first_te_done: 0u8,
        is_chunked: 0u8,
        te_bad: 0u8,
        first_cl_done: 0u8,
        has_cl: 0u8,
        cl_bad: 0u8,
        cl_tmp: 0usize,
        cl_has_digit: 0u8,
        cl_trailing_ws: 0u8,
        cl_line_bad: 0u8,
        content_length: 0usize,
        cur_chunk_len: 0usize,
        hex_nonempty: 0u8,
        chunk_rem: 0usize,
        chunk_count: 0usize,
        body_total_len: 0usize,
        chunk_err: 0u8,
        too_many_chunks: 0u8,
        chunk_done: 0u8,
        missing_framing: 0u8,
    };
    let mut chunk_offs = [0usize; MAX_HTTP_CHUNKS];
    let mut chunk_lens = [0usize; MAX_HTTP_CHUNKS];

    let ghost active_resp = resp@.subrange(0, secret_len as int);
    let ghost mut st = spec_http_init_state();
    proof {
        reveal(spec_http_geom_ok);
        reveal(spec_status_prefix_ok);
        reveal(HttpDeScalars::matches_state);
        assert(spec_sum_chunk_lens(st.chunk_lens, 0) == 0);
        assert(spec_http_geom_ok(st, 0, is_head_req));
    }

    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == resp@.len(),
            n <= MAX_HTTP_RESP_LEN,
            secret_len <= n,
            head_flag == if is_head_req { 1u8 } else { 0u8 },
            active_resp =~= resp@.subrange(0, secret_len as int),
            sc.wf(),
            forall|k: int| 0 <= k < MAX_HTTP_CHUNKS ==> (
                chunk_offs@[k] <= MAX_HTTP_RESP_LEN && chunk_lens@[k] <= MAX_HTTP_RESP_LEN
            ),
            ({
                let act_i: int = if i <= secret_len { i as int } else { secret_len as int };
                &&& st == spec_http_run(resp@.subrange(0, act_i), is_head_req)
                &&& sc.matches_state(st, chunk_offs@, chunk_lens@)
                &&& spec_http_geom_ok(st, act_i, is_head_req)
                &&& spec_status_prefix_ok(active_resp, act_i, sc.status_ok == 1u8, sc.status_acc)
            }),
        decreases n - i,
    {
        let active = ct_lt_usize(i, secret_len);
        let b = resp[i];
        let ghost prev_offs = chunk_offs@;
        let ghost prev_lens = chunk_lens@;
        let ghost prev_st = st;
        let ghost sc_0 = sc;
        let ghost ok0 = sc.status_ok == 1u8;
        let ghost acc0 = sc.status_acc;

        proof {
            lemma_reveal_geom_bounds(st, if i <= secret_len { i as int } else { secret_len as int }, is_head_req);
            lemma_reveal_for_status_chunk(sc_0, prev_st, prev_offs, prev_lens);
        }

        http_deframe_status_step(&mut sc, i, b, active);
        let ghost ok1 = sc.status_ok == 1u8;
        let ghost acc1 = sc.status_acc;
        let ghost st_s = if active == 1u8 {
            lemma_status_step_matches(sc_0, sc, prev_offs, prev_lens, prev_st)
        } else {
            prev_st
        };
        let (hdr_crlf_end, hdr_next_phase) =
            http_deframe_hdr_step(&mut sc, i, b, active, head_flag, Ghost(st_s), Ghost(prev_offs), Ghost(prev_lens));
        let ghost st_h = if active == 1u8 {
            spec_http_hdr_step(st_s, i as int, b, head_flag == 1u8).0
        } else {
            prev_st
        };
        http_deframe_chunk_step(
            &mut sc,
            &mut chunk_offs,
            &mut chunk_lens,
            i,
            b,
            active,
            hdr_crlf_end,
            hdr_next_phase,
            Ghost(st_h),
        );

        proof {
            if active == 1u8 {
                lemma_status_prefix_step(active_resp, i as int, b, ok0, acc0, ok1, acc1);
                lemma_fold_spec_http_step(prev_st, st_s, i as int, b, ok1, acc1, is_head_req, hdr_crlf_end == 1u8, hdr_next_phase);
                lemma_spec_http_run_snoc(resp@, i as int, is_head_req);
                lemma_spec_http_step_geom(prev_st, i as int, b, is_head_req);
                st = spec_http_step(prev_st, i as int, b, is_head_req);
            }
        }

        i += 1;
    }

    proof {
        assert(resp@.subrange(0, if n <= secret_len { n as int } else { secret_len as int }) =~= active_resp);
    }

    http_deframe_finalize_ct(
        &sc,
        chunk_offs,
        chunk_lens,
        secret_len,
        head_flag,
        Ghost(active_resp),
        Ghost(st),
        Ghost(is_head_req),
    )
}

/// Copy de-framed body segments described by an already-released `HttpFramingDesc`
/// using ordinary slice copies into `out[..total_len]`.
pub fn http_copy_body_from_desc(
    resp: &[u8],
    desc: &HttpFramingDesc,
    out: &mut [u8],
) -> (res: Option<usize>)
    requires
        desc.chunk_count <= MAX_HTTP_CHUNKS,
        desc.complete ==> forall|c: int| 0 <= c < desc.chunk_count ==> {
            &&& desc.hdr_end <= desc.chunk_offs@[c]
            &&& desc.chunk_offs@[c] + desc.chunk_lens@[c] <= resp@.len()
        },
        desc.complete ==> spec_sum_chunk_lens(desc.chunk_lens@, desc.chunk_count as int) == desc.body_total_len,
    ensures
        final(out)@.len() == old(out)@.len(),
        res matches Some(n) ==> {
            &&& n <= final(out)@.len()
            &&& n == desc.body_total_len
            &&& final(out)@.subrange(0, n as int) =~= spec_concat_chunks(resp@, desc.chunk_offs@, desc.chunk_lens@, desc.chunk_count as int)
            &&& final(out)@.subrange(n as int, final(out)@.len() as int) =~= old(out)@.subrange(n as int, old(out)@.len() as int)
        },
        (desc.valid && desc.complete && desc.body_total_len <= old(out)@.len()) ==> res == Some(desc.body_total_len),
{
    if !desc.valid || !desc.complete || desc.chunk_count > MAX_HTTP_CHUNKS {
        return None;
    }
    if desc.body_total_len > out.len() {
        return None;
    }
    let mut out_pos: usize = 0;
    let mut c: usize = 0;
    proof {
        reveal(spec_concat_chunks);
    }
    while c < desc.chunk_count
        invariant
            0 <= c <= desc.chunk_count,
            desc.chunk_count <= MAX_HTTP_CHUNKS,
            desc.valid,
            desc.complete,
            desc.body_total_len <= out@.len(),
            out@.len() == old(out)@.len(),
            out_pos <= desc.body_total_len,
            out_pos <= out@.len(),
            out_pos == spec_sum_chunk_lens(desc.chunk_lens@, c as int),
            spec_sum_chunk_lens(desc.chunk_lens@, desc.chunk_count as int) == desc.body_total_len,
            forall|k: int| 0 <= k < desc.chunk_count ==> desc.chunk_offs@[k] + desc.chunk_lens@[k] <= resp@.len(),
            out@.subrange(0, out_pos as int) =~= spec_concat_chunks(resp@, desc.chunk_offs@, desc.chunk_lens@, c as int),
            out@.subrange(out_pos as int, out@.len() as int) =~= old(out)@.subrange(out_pos as int, old(out)@.len() as int),
        decreases desc.chunk_count - c,
    {
        let off = desc.chunk_offs[c];
        let clen = desc.chunk_lens[c];
        proof {
            lemma_sum_chunk_lens_mono(desc.chunk_lens@, c as int, desc.chunk_count as int);
            lemma_sum_chunk_lens_mono(desc.chunk_lens@, (c + 1) as int, desc.chunk_count as int);
        }
        if off > resp.len() || clen > resp.len() - off || clen > out.len() - out_pos {
            return None;
        }
        let ghost prev_out = out@;
        let mut j: usize = 0;
        while j < clen
            invariant
                0 <= j <= clen,
                off + clen <= resp@.len(),
                out_pos + clen <= out@.len(),
                resp@.len() <= usize::MAX,
                out@.len() <= usize::MAX,
                out@.len() == old(out)@.len(),
                prev_out.len() == out@.len(),
                forall|k: int| 0 <= k < out_pos ==> (#[trigger] out@[k]) == prev_out[k],
                forall|k: int| 0 <= k < j ==> (#[trigger] out@[out_pos as int + k]) == resp@[off as int + k],
                forall|k: int| (out_pos + j) as int <= k < out@.len() ==> (#[trigger] out@[k]) == prev_out[k],
            decreases clen - j,
        {
            proof {
                assert(off + j < off + clen);
                assert(out_pos + j < out_pos + clen);
            }
            out[out_pos + j] = resp[off + j];
            j += 1;
        }
        proof {
            reveal(spec_concat_chunks);
            let prev_concat = spec_concat_chunks(resp@, desc.chunk_offs@, desc.chunk_lens@, c as int);
            assert(out@.subrange(0, out_pos as int) =~= prev_out.subrange(0, out_pos as int));
            assert(out@.subrange(0, out_pos as int) =~= prev_concat);
            assert forall|m: int| 0 <= m < clen as int implies
                #[trigger] out@.subrange(out_pos as int, (out_pos + clen) as int)[m]
                    == resp@.subrange(off as int, (off + clen) as int)[m]
            by {
                assert(out@[out_pos as int + m] == resp@[off as int + m]);
            }
            assert(out@.subrange(out_pos as int, (out_pos + clen) as int) =~= resp@.subrange(off as int, (off + clen) as int));
            assert(out@.subrange(0, (out_pos + clen) as int) =~= out@.subrange(0, out_pos as int) + out@.subrange(out_pos as int, (out_pos + clen) as int));
            assert(out@.subrange(0, (out_pos + clen) as int) =~= spec_concat_chunks(resp@, desc.chunk_offs@, desc.chunk_lens@, (c + 1) as int));
            assert forall|m: int| 0 <= m < (out@.len() - (out_pos + clen)) as int implies
                #[trigger] out@.subrange((out_pos + clen) as int, out@.len() as int)[m]
                    == old(out)@.subrange((out_pos + clen) as int, old(out)@.len() as int)[m]
            by {
                let idx = (out_pos + clen) as int + m;
                assert(out@[idx] == prev_out[idx]);
                assert(prev_out.subrange(out_pos as int, prev_out.len() as int)[clen as int + m]
                    == old(out)@.subrange(out_pos as int, old(out)@.len() as int)[clen as int + m]);
            }
            assert(out@.subrange((out_pos + clen) as int, out@.len() as int) =~= old(out)@.subrange((out_pos + clen) as int, old(out)@.len() as int));
        }
        out_pos = out_pos + clen;
        c += 1;
    }
    proof {
        assert(out_pos == spec_sum_chunk_lens(desc.chunk_lens@, desc.chunk_count as int));
    }
    Some(out_pos)
}

} // verus!
