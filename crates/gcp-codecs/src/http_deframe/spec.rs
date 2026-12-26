//! Pure specifications and soundness proofs for constant-time HTTP/1.1 + chunked deframing.

use vstd::prelude::*;

verus! {

pub const MAX_HTTP_CHUNKS: usize = 32;
pub const MAX_HTTP_RESP_LEN: usize = 16384;

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HttpFramingDesc {
    pub valid: bool,
    pub complete: bool,
    pub is_chunked: bool,
    pub has_content_length: bool,
    pub status_code: u16,
    pub _pad: [u8; 2],
    pub hdr_end: usize,
    pub content_length: usize,
    pub chunk_count: usize,
    pub chunk_offs: [usize; MAX_HTTP_CHUNKS],
    pub chunk_lens: [usize; MAX_HTTP_CHUNKS],
    pub body_total_len: usize,
}

#[cfg(not(verus_only))]
const _: () = {
    // HttpFramingDesc layout check (64-bit target): exact 552 bytes, zero implicit padding.
    assert!(core::mem::size_of::<HttpFramingDesc>() == 552);
};

pub ghost struct SpecHttpFraming {
    pub valid: bool,
    pub complete: bool,
    pub status_code: u16,
    pub hdr_end: usize,
    pub is_chunked: bool,
    pub content_length: usize,
    pub has_content_length: bool,
    pub chunk_count: usize,
    pub chunk_offs: Seq<usize>,
    pub chunk_lens: Seq<usize>,
    pub body_total_len: usize,
}

impl HttpFramingDesc {
    pub open spec fn matches_spec(self, s: SpecHttpFraming) -> bool {
        &&& self.valid == s.valid
        &&& self.complete == s.complete
        &&& self.status_code == s.status_code
        &&& self.hdr_end == s.hdr_end
        &&& self.is_chunked == s.is_chunked
        &&& self.content_length == s.content_length
        &&& self.has_content_length == s.has_content_length
        &&& self.chunk_count == s.chunk_count
        &&& self.chunk_offs@ =~= s.chunk_offs
        &&& self.chunk_lens@ =~= s.chunk_lens
        &&& self.body_total_len == s.body_total_len
    }
}

pub open spec fn spec_sum_chunk_lens(lens: Seq<usize>, count: int) -> int
    decreases count,
{
    if count <= 0 {
        0
    } else {
        spec_sum_chunk_lens(lens, count - 1) + (lens[count - 1] as int)
    }
}

pub(crate) proof fn lemma_sum_chunk_lens_ext(a: Seq<usize>, b: Seq<usize>, count: int)
    requires
        0 <= count <= a.len(),
        0 <= count <= b.len(),
        forall|k: int| 0 <= k < count ==> a[k] == b[k],
    ensures
        spec_sum_chunk_lens(a, count) == spec_sum_chunk_lens(b, count),
    decreases count,
{
    if count > 0 {
        lemma_sum_chunk_lens_ext(a, b, count - 1);
    }
}

pub(crate) proof fn lemma_sum_chunk_lens_mono(lens: Seq<usize>, a: int, b: int)
    requires
        0 <= a <= b <= lens.len(),
    ensures
        spec_sum_chunk_lens(lens, a) <= spec_sum_chunk_lens(lens, b),
    decreases b - a,
{
    if a < b {
        lemma_sum_chunk_lens_mono(lens, a, b - 1);
    }
}

#[verifier::opaque]
pub open spec fn spec_ascii_to_lower(b: u8) -> u8 {
    if 0x41u8 <= b && b <= 0x5au8 { (b + 0x20u8) as u8 } else { b }
}

#[verifier::opaque]
pub open spec fn spec_hex_nibble(b: u8) -> Option<u8> {
    if 0x30u8 <= b && b <= 0x39u8 {
        Some((b - 0x30u8) as u8)
    } else if 0x61u8 <= b && b <= 0x66u8 {
        Some((b - 0x61u8 + 10u8) as u8)
    } else if 0x41u8 <= b && b <= 0x46u8 {
        Some((b - 0x41u8 + 10u8) as u8)
    } else {
        None
    }
}

pub open spec fn spec_te_prefix() -> Seq<u8> {
    seq![
        0x74u8, 0x72, 0x61, 0x6e, 0x73, 0x66, 0x65, 0x72, 0x2d,
        0x65, 0x6e, 0x63, 0x6f, 0x64, 0x69, 0x6e, 0x67, 0x3a,
    ]
}

#[verifier::opaque]
pub open spec fn spec_step_prefix_18(state: u8, b_low: u8) -> u8 {
    if state == 18u8 {
        18u8
    } else if state < 18u8 && b_low == spec_te_prefix()[state as int] {
        (state + 1u8) as u8
    } else {
        255u8
    }
}

pub open spec fn spec_cl_prefix() -> Seq<u8> {
    seq![
        0x63u8, 0x6f, 0x6e, 0x74, 0x65, 0x6e, 0x74, 0x2d,
        0x6c, 0x65, 0x6e, 0x67, 0x74, 0x68, 0x3a,
    ]
}

#[verifier::opaque]
pub open spec fn spec_step_prefix_15(state: u8, b_low: u8) -> u8 {
    if state == 15u8 {
        15u8
    } else if state < 15u8 && b_low == spec_cl_prefix()[state as int] {
        (state + 1u8) as u8
    } else {
        255u8
    }
}

pub open spec fn spec_chunked_word() -> Seq<u8> {
    seq![0x63u8, 0x68, 0x75, 0x6e, 0x6b, 0x65, 0x64]
}

#[verifier::opaque]
pub open spec fn spec_step_chunked_word(cm: u8, b_low: u8) -> u8 {
    let is_ows = b_low == 0x20u8 || b_low == 0x09u8;
    if cm == 0u8 {
        if is_ows {
            0u8
        } else if b_low == 0x63u8 {
            1u8
        } else {
            8u8
        }
    } else if cm < 7u8 {
        if b_low == spec_chunked_word()[cm as int] {
            (cm + 1u8) as u8
        } else {
            8u8
        }
    } else if cm == 7u8 {
        if is_ows {
            7u8
        } else {
            8u8
        }
    } else {
        8u8
    }
}

pub(crate) proof fn lemma_spec_http_char_bounds(b: u8, te: u8, cl: u8, cm: u8)
    ensures
        spec_step_prefix_18(te, b) <= 18u8 || spec_step_prefix_18(te, b) == 255u8,
        spec_step_prefix_15(cl, b) <= 15u8 || spec_step_prefix_15(cl, b) == 255u8,
        spec_step_chunked_word(cm, b) <= 8u8,
        spec_hex_nibble(b) matches Some(v) ==> v < 16u8,
{
    reveal(spec_step_prefix_18);
    reveal(spec_step_prefix_15);
    reveal(spec_step_chunked_word);
    reveal(spec_hex_nibble);
}

pub open spec fn spec_http1_lit() -> Seq<u8> {
    seq![0x48u8, 0x54, 0x54, 0x50, 0x2f, 0x31, 0x2e]
}

pub ghost struct SpecHttpState {
    pub phase: u8,
    pub status_ok: bool,
    pub status_acc: u16,
    pub in_status_line: bool,
    pub at_line_start: bool,
    pub empty_line_cr: bool,
    pub prev_was_cr: bool,
    pub found_hdr: bool,
    pub hdr_end: usize,
    pub te_state: u8,
    pub cl_state: u8,
    pub te_cm: u8,
    pub te_found_line: bool,
    pub first_te_done: bool,
    pub is_chunked: bool,
    pub te_bad: bool,
    pub first_cl_done: bool,
    pub has_cl: bool,
    pub cl_bad: bool,
    pub cl_tmp: usize,
    pub cl_has_digit: bool,
    pub cl_trailing_ws: bool,
    pub cl_line_bad: bool,
    pub content_length: usize,
    pub cur_chunk_len: usize,
    pub hex_nonempty: bool,
    pub chunk_rem: usize,
    pub chunk_count: usize,
    pub chunk_offs: Seq<usize>,
    pub chunk_lens: Seq<usize>,
    pub body_total_len: usize,
    pub chunk_err: bool,
    pub too_many_chunks: bool,
    pub chunk_done: bool,
    pub missing_framing: bool,
}

pub open spec fn spec_http_init_state() -> SpecHttpState {
    SpecHttpState {
        phase: 0u8,
        status_ok: true,
        status_acc: 0u16,
        in_status_line: true,
        at_line_start: false,
        empty_line_cr: false,
        prev_was_cr: false,
        found_hdr: false,
        hdr_end: 0usize,
        te_state: 0u8,
        cl_state: 0u8,
        te_cm: 0u8,
        te_found_line: false,
        first_te_done: false,
        is_chunked: false,
        te_bad: false,
        first_cl_done: false,
        has_cl: false,
        cl_bad: false,
        cl_tmp: 0usize,
        cl_has_digit: false,
        cl_trailing_ws: false,
        cl_line_bad: false,
        content_length: 0usize,
        cur_chunk_len: 0usize,
        hex_nonempty: false,
        chunk_rem: 0usize,
        chunk_count: 0usize,
        chunk_offs: Seq::new(MAX_HTTP_CHUNKS as nat, |_k: int| 0usize),
        chunk_lens: Seq::new(MAX_HTTP_CHUNKS as nat, |_k: int| 0usize),
        body_total_len: 0usize,
        chunk_err: false,
        too_many_chunks: false,
        chunk_done: false,
        missing_framing: false,
    }
}

pub open spec fn spec_http_status_step(status_ok: bool, status_acc: u16, pos: int, b: u8) -> (bool, u16) {
    if pos < 7 {
        (status_ok && (pos >= 0 && b == spec_http1_lit()[pos]), status_acc)
    } else if pos == 7 {
        (status_ok && (b == 0x30u8 || b == 0x31u8), status_acc)
    } else if pos == 8 {
        (status_ok && b == 0x20u8, status_acc)
    } else if pos == 9 {
        let is_d = 0x31u8 <= b && b <= 0x39u8;
        let d: u16 = if is_d { ((b - 0x30u8) as u16) } else { 0u16 };
        (status_ok && is_d, (d * 100u16) as u16)
    } else if pos == 10 {
        let is_d = 0x30u8 <= b && b <= 0x39u8;
        let d: u16 = if is_d { ((b - 0x30u8) as u16) } else { 0u16 };
        (status_ok && is_d, (status_acc + d * 10u16) as u16)
    } else if pos == 11 {
        let is_d = 0x30u8 <= b && b <= 0x39u8;
        let d: u16 = if is_d { ((b - 0x30u8) as u16) } else { 0u16 };
        (status_ok && is_d, (status_acc + d) as u16)
    } else if pos == 12 {
        (status_ok && (b == 0x20u8 || b == 0x0du8), status_acc)
    } else {
        (status_ok, status_acc)
    }
}

#[verifier::opaque]
pub open spec fn spec_http_hdr_step(
    st: SpecHttpState,
    pos: int,
    b: u8,
    is_head_req: bool,
) -> (SpecHttpState, bool, u8) {
    if st.phase != 0u8 {
        (st, false, st.phase)
    } else if st.in_status_line {
        if st.prev_was_cr && b == 0x0au8 {
            (SpecHttpState {
                in_status_line: false,
                empty_line_cr: false,
                at_line_start: true,
                prev_was_cr: false,
                te_state: 0u8,
                cl_state: 0u8,
                te_cm: 0u8,
                te_found_line: false,
                cl_tmp: 0usize,
                cl_has_digit: false,
                cl_trailing_ws: false,
                cl_line_bad: false,
                ..st
            }, false, 0u8)
        } else {
            (SpecHttpState {
                prev_was_cr: b == 0x0du8,
                ..st
            }, false, 0u8)
        }
    } else if st.empty_line_cr && st.prev_was_cr && b == 0x0au8 {
        let hdr_status_ge_200 = st.status_ok && st.status_acc >= 200u16;
        let hdr_nodata = is_head_req || st.status_acc == 204u16 || st.status_acc == 304u16;
        let hdr_te_cl_conflict = st.first_te_done && st.first_cl_done;
        let hdr_chunked_ok = st.is_chunked && !st.te_bad && !hdr_te_cl_conflict;
        let hdr_raw_ok = st.has_cl && !st.cl_bad && !st.te_bad && !st.first_te_done;
        let next_p: u8 = if !hdr_status_ge_200 {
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
        let miss = st.missing_framing
            || (hdr_status_ge_200 && !hdr_nodata && !st.is_chunked && !st.has_cl && !st.te_bad);
        (SpecHttpState {
            empty_line_cr: false,
            prev_was_cr: false,
            found_hdr: true,
            hdr_end: (pos + 1) as usize,
            missing_framing: miss,
            ..st
        }, true, next_p)
    } else if st.prev_was_cr && b == 0x0au8 {
        let commit_te = !st.first_te_done && st.te_state == 18u8;
        let dup_te = st.first_te_done && st.te_state == 18u8;
        let commit_cl = !st.first_cl_done && st.cl_state == 15u8;
        let dup_cl = st.first_cl_done && st.cl_state == 15u8;
        let cl_valid_here = !st.cl_line_bad && st.cl_has_digit;
        (SpecHttpState {
            empty_line_cr: false,
            at_line_start: true,
            prev_was_cr: false,
            first_te_done: st.first_te_done || commit_te,
            is_chunked: st.is_chunked || (commit_te && st.te_found_line),
            te_bad: st.te_bad || (commit_te && !st.te_found_line) || dup_te,
            first_cl_done: st.first_cl_done || commit_cl,
            has_cl: st.has_cl || (commit_cl && cl_valid_here),
            cl_bad: st.cl_bad || (commit_cl && !cl_valid_here) || dup_cl,
            content_length: if commit_cl && cl_valid_here { st.cl_tmp } else { st.content_length },
            te_state: 0u8,
            cl_state: 0u8,
            te_cm: 0u8,
            te_found_line: false,
            cl_tmp: 0usize,
            cl_has_digit: false,
            cl_trailing_ws: false,
            cl_line_bad: false,
            ..st
        }, false, 0u8)
    } else if st.at_line_start && b == 0x0du8 {
        (SpecHttpState {
            empty_line_cr: true,
            at_line_start: false,
            prev_was_cr: true,
            ..st
        }, false, 0u8)
    } else if b == 0x0du8 {
        (SpecHttpState {
            empty_line_cr: false,
            at_line_start: false,
            prev_was_cr: true,
            ..st
        }, false, 0u8)
    } else {
        let b_low = spec_ascii_to_lower(b);
        let te_is_val = st.te_state == 18u8;
        let cl_is_val = st.cl_state == 15u8;
        let next_te_state = if te_is_val { st.te_state } else { spec_step_prefix_18(st.te_state, b_low) };
        let next_cl_state = if cl_is_val { st.cl_state } else { spec_step_prefix_15(st.cl_state, b_low) };
        let next_te_cm = if te_is_val { spec_step_chunked_word(st.te_cm, b_low) } else { st.te_cm };
        let next_te_found = if te_is_val { next_te_cm == 7u8 } else { st.te_found_line };
        let is_ows = b == 0x20u8 || b == 0x09u8;
        let is_dec = 0x30u8 <= b && b <= 0x39u8;
        let cl_can_mul = st.cl_tmp < 0x0666_6666usize;
        let cl_good_d = is_dec && !st.cl_trailing_ws && cl_can_mul;
        let cl_bad_ch = !is_ows && !cl_good_d;
        let cl_enter_tws = is_ows && st.cl_has_digit;
        let d_val: usize = if is_dec { (b - 0x30u8) as usize } else { 0usize };
        let next_cl_tmp = if cl_is_val && cl_good_d { (st.cl_tmp * 10 + d_val) as usize } else { st.cl_tmp };
        (SpecHttpState {
            empty_line_cr: false,
            at_line_start: false,
            prev_was_cr: false,
            te_state: next_te_state,
            cl_state: next_cl_state,
            te_cm: next_te_cm,
            te_found_line: next_te_found,
            cl_tmp: next_cl_tmp,
            cl_has_digit: st.cl_has_digit || (cl_is_val && cl_good_d),
            cl_trailing_ws: st.cl_trailing_ws || (cl_is_val && cl_enter_tws),
            cl_line_bad: st.cl_line_bad || (cl_is_val && cl_bad_ch),
            ..st
        }, false, 0u8)
    }
}

#[verifier::opaque]
pub open spec fn spec_http_chunk_step(
    st: SpecHttpState,
    pos: int,
    b: u8,
    hdr_crlf_end: bool,
    hdr_next_phase: u8,
) -> SpecHttpState {
    let nib_opt = spec_hex_nibble(b);
    let is_ext_sep = b == 0x3bu8 || b == 0x20u8 || b == 0x09u8;
    let is_cr = b == 0x0du8;
    let is_lf = b == 0x0au8;
    if st.phase == 0u8 {
        if hdr_crlf_end {
            SpecHttpState { phase: hdr_next_phase, ..st }
        } else {
            st
        }
    } else if st.phase == 1u8 {
        if nib_opt.is_some() {
            let can_shift = st.cur_chunk_len <= (MAX_HTTP_RESP_LEN / 16);
            let safe = if can_shift { st.cur_chunk_len } else { 0usize };
            let cand = (safe * 16 + (nib_opt.unwrap() as usize)) as usize;
            if can_shift && cand <= MAX_HTTP_RESP_LEN {
                SpecHttpState { cur_chunk_len: cand, hex_nonempty: true, ..st }
            } else {
                SpecHttpState { phase: 13u8, chunk_err: true, ..st }
            }
        } else if is_ext_sep && st.hex_nonempty {
            SpecHttpState { phase: 2u8, ..st }
        } else if is_cr && st.hex_nonempty {
            SpecHttpState { phase: 3u8, ..st }
        } else {
            SpecHttpState { phase: 13u8, chunk_err: true, ..st }
        }
    } else if st.phase == 2u8 {
        if is_cr {
            SpecHttpState { phase: 3u8, ..st }
        } else {
            st
        }
    } else if st.phase == 3u8 {
        if !is_lf {
            SpecHttpState { phase: 13u8, chunk_err: true, ..st }
        } else if st.cur_chunk_len == 0 {
            SpecHttpState { phase: 7u8, ..st }
        } else if st.chunk_count >= MAX_HTTP_CHUNKS {
            SpecHttpState { phase: 13u8, too_many_chunks: true, ..st }
        } else if st.cur_chunk_len > MAX_HTTP_RESP_LEN - st.body_total_len {
            SpecHttpState { phase: 13u8, chunk_err: true, ..st }
        } else {
            SpecHttpState {
                phase: 4u8,
                chunk_offs: st.chunk_offs.update(st.chunk_count as int, (pos + 1) as usize),
                chunk_lens: st.chunk_lens.update(st.chunk_count as int, st.cur_chunk_len),
                chunk_count: (st.chunk_count + 1) as usize,
                body_total_len: (st.body_total_len + st.cur_chunk_len) as usize,
                chunk_rem: st.cur_chunk_len,
                ..st
            }
        }
    } else if st.phase == 4u8 {
        let next_rem = if st.chunk_rem > 0 { (st.chunk_rem - 1) as usize } else { 0usize };
        let next_p = if next_rem == 0 { 5u8 } else { 4u8 };
        SpecHttpState { phase: next_p, chunk_rem: next_rem, ..st }
    } else if st.phase == 5u8 {
        if is_cr {
            SpecHttpState { phase: 6u8, ..st }
        } else {
            SpecHttpState { phase: 13u8, chunk_err: true, ..st }
        }
    } else if st.phase == 6u8 {
        if is_lf {
            SpecHttpState { phase: 1u8, cur_chunk_len: 0usize, hex_nonempty: false, ..st }
        } else {
            SpecHttpState { phase: 13u8, chunk_err: true, ..st }
        }
    } else if st.phase == 7u8 {
        if is_cr {
            SpecHttpState { phase: 10u8, ..st }
        } else {
            SpecHttpState { phase: 8u8, ..st }
        }
    } else if st.phase == 8u8 {
        if is_cr {
            SpecHttpState { phase: 9u8, ..st }
        } else {
            st
        }
    } else if st.phase == 9u8 {
        if is_lf {
            SpecHttpState { phase: 7u8, ..st }
        } else {
            SpecHttpState { phase: 13u8, chunk_err: true, ..st }
        }
    } else if st.phase == 10u8 {
        if is_lf {
            SpecHttpState { phase: 12u8, chunk_done: true, ..st }
        } else {
            SpecHttpState { phase: 13u8, chunk_err: true, ..st }
        }
    } else {
        st
    }
}

#[verifier::opaque]
pub open spec fn spec_http_with_status(st: SpecHttpState, pos: int, b: u8) -> SpecHttpState {
    let (ok1, acc1) = spec_http_status_step(st.status_ok, st.status_acc, pos, b);
    SpecHttpState { status_ok: ok1, status_acc: acc1, ..st }
}

#[verifier::opaque]
pub open spec fn spec_http_step(st: SpecHttpState, pos: int, b: u8, is_head_req: bool) -> SpecHttpState {
    let st_s = spec_http_with_status(st, pos, b);
    let (st_h, hdr_end_ev, hdr_next_p) = spec_http_hdr_step(st_s, pos, b, is_head_req);
    spec_http_chunk_step(st_h, pos, b, hdr_end_ev, hdr_next_p)
}

pub open spec fn spec_http_run(resp: Seq<u8>, is_head_req: bool) -> SpecHttpState
    decreases resp.len(),
{
    if resp.len() == 0 {
        spec_http_init_state()
    } else {
        let prev = spec_http_run(resp.subrange(0, (resp.len() - 1) as int), is_head_req);
        spec_http_step(prev, (resp.len() - 1) as int, resp[(resp.len() - 1) as int], is_head_req)
    }
}

#[verifier::opaque]
pub open spec fn spec_http_finalize(st: SpecHttpState, secret_len: int, is_head_req: bool) -> SpecHttpFraming {
    let len_ge_12 = secret_len >= 12;
    let final_status_ok = st.status_ok && len_ge_12;
    let status_val = if final_status_ok { st.status_acc } else { 0u16 };
    let status_ge_200 = final_status_ok && status_val >= 200u16;
    let head_or_nodata = is_head_req || status_val == 204u16 || status_val == 304u16;
    let avail_body = if secret_len >= (st.hdr_end as int) { secret_len - (st.hdr_end as int) } else { 0 };
    let raw_len_ok = st.found_hdr
        && status_ge_200
        && !head_or_nodata
        && !st.is_chunked
        && !st.first_te_done
        && !st.te_bad
        && st.has_cl
        && !st.cl_bad
        && st.content_length <= MAX_HTTP_RESP_LEN
        && avail_body >= (st.content_length as int);
    let raw_cc: usize = if st.content_length != 0 { 1usize } else { 0usize };
    let out_offs = if raw_len_ok { st.chunk_offs.update(0, st.hdr_end) } else { st.chunk_offs };
    let out_lens = if raw_len_ok { st.chunk_lens.update(0, st.content_length) } else { st.chunk_lens };
    let cc_cand = if raw_len_ok { raw_cc } else { st.chunk_count };
    let bt_cand = if raw_len_ok { st.content_length } else { st.body_total_len };
    let bad_status = (len_ge_12 || st.found_hdr) && !status_ge_200;
    let bad_cl = st.found_hdr && st.cl_bad;
    let bad_te = st.found_hdr && (st.te_bad || (st.first_te_done && st.first_cl_done));
    let valid = !bad_status && !bad_cl && !bad_te && !st.missing_framing && !st.chunk_err && !st.too_many_chunks;
    let complete = st.found_hdr
        && status_ge_200
        && valid
        && (head_or_nodata || (st.is_chunked && st.chunk_done) || raw_len_ok);
    SpecHttpFraming {
        valid,
        complete,
        status_code: status_val,
        hdr_end: if st.found_hdr { st.hdr_end } else { 0usize },
        is_chunked: st.is_chunked,
        content_length: st.content_length,
        has_content_length: st.has_cl,
        chunk_count: if complete { cc_cand } else { 0usize },
        chunk_offs: out_offs,
        chunk_lens: out_lens,
        body_total_len: if complete { bt_cand } else { 0usize },
    }
}

pub open spec fn spec_http_deframe(resp: Seq<u8>, is_head_req: bool) -> SpecHttpFraming {
    spec_http_finalize(spec_http_run(resp, is_head_req), resp.len() as int, is_head_req)
}

/// Declarative concatenation of body chunks described by `(offs, lens, count)`.
#[verifier::opaque]
pub open spec fn spec_concat_chunks(
    resp: Seq<u8>,
    offs: Seq<usize>,
    lens: Seq<usize>,
    count: int,
) -> Seq<u8>
    decreases count,
{
    if count <= 0 {
        Seq::empty()
    } else {
        let prev = spec_concat_chunks(resp, offs, lens, count - 1);
        let off = offs[count - 1] as int;
        let clen = lens[count - 1] as int;
        prev + resp.subrange(off, off + clen)
    }
}

pub(crate) proof fn lemma_spec_http_run_sound(resp: Seq<u8>, is_head_req: bool)
    requires
        resp.len() <= MAX_HTTP_RESP_LEN,
    ensures ({
        let st = spec_http_run(resp, is_head_req);
        &&& (st.phase == 0u8 ==> !st.found_hdr)
        &&& (st.found_hdr ==> st.phase != 0u8)
        &&& ((st.phase == 0u8 && st.prev_was_cr) ==> (resp.len() >= 1 && resp[resp.len() as int - 1] == 0x0du8))
        &&& ((st.phase == 0u8 && st.empty_line_cr) ==> (
            !st.in_status_line
                && resp.len() >= 3
                && resp[resp.len() as int - 3] == 0x0du8
                && resp[resp.len() as int - 2] == 0x0au8
                && resp[resp.len() as int - 1] == 0x0du8
        ))
        &&& ((st.phase == 0u8 && st.at_line_start) ==> (
            !st.in_status_line
                && resp.len() >= 2
                && resp[resp.len() as int - 2] == 0x0du8
                && resp[resp.len() as int - 1] == 0x0au8
        ))
        &&& (st.found_hdr ==> (
            4 <= st.hdr_end
                && st.hdr_end <= resp.len()
                && resp[st.hdr_end as int - 4] == 0x0du8
                && resp[st.hdr_end as int - 3] == 0x0au8
                && resp[st.hdr_end as int - 2] == 0x0du8
                && resp[st.hdr_end as int - 1] == 0x0au8
        ))
        &&& (st.status_ok ==> {
            &&& (forall|k: int| 0 <= k < resp.len() && k < 7 ==> (#[trigger] resp[k]) == spec_http1_lit()[k])
            &&& (resp.len() >= 8 ==> (resp[7] == 0x30u8 || resp[7] == 0x31u8))
            &&& (resp.len() >= 9 ==> resp[8] == 0x20u8)
            &&& (resp.len() >= 10 ==> (0x31u8 <= resp[9] && resp[9] <= 0x39u8))
            &&& (resp.len() >= 11 ==> (0x30u8 <= resp[10] && resp[10] <= 0x39u8))
            &&& (resp.len() >= 12 ==> (0x30u8 <= resp[11] && resp[11] <= 0x39u8))
            &&& (resp.len() >= 10 && resp.len() < 11 ==> st.status_acc == ((resp[9] - 0x30u8) as int * 100))
            &&& (resp.len() >= 11 && resp.len() < 12 ==> st.status_acc == ((resp[9] - 0x30u8) as int * 100 + (resp[10] - 0x30u8) as int * 10))
            &&& (resp.len() >= 12 ==> st.status_acc == ((resp[9] - 0x30u8) as int * 100 + (resp[10] - 0x30u8) as int * 10 + (resp[11] - 0x30u8) as int))
            &&& (resp.len() >= 13 ==> (resp[12] == 0x20u8 || resp[12] == 0x0du8))
        })
    }),
    decreases resp.len(),
{
    if resp.len() == 0 {
        return;
    }
    let prefix = resp.subrange(0, resp.len() as int - 1);
    let pos = resp.len() as int - 1;
    let b = resp[pos];
    lemma_spec_http_run_sound(prefix, is_head_req);
    let prev = spec_http_run(prefix, is_head_req);
    let st_s = spec_http_with_status(prev, pos, b);
    let (st_h, hdr_end_ev, hdr_next_p) = spec_http_hdr_step(st_s, pos, b, is_head_req);
    let st = spec_http_chunk_step(st_h, pos, b, hdr_end_ev, hdr_next_p);
    assert(st == spec_http_run(resp, is_head_req)) by {
        reveal(spec_http_step);
    }
    assert forall|k: int| 0 <= k < prefix.len() implies prefix[k] == resp[k] by {}
    assert(st_s.phase == prev.phase
        && st_s.found_hdr == prev.found_hdr
        && st_s.hdr_end == prev.hdr_end
        && st_s.in_status_line == prev.in_status_line
        && st_s.at_line_start == prev.at_line_start
        && st_s.empty_line_cr == prev.empty_line_cr
        && st_s.prev_was_cr == prev.prev_was_cr
        && (st_s.status_ok ==> {
            &&& prev.status_ok
            &&& (pos < 7 ==> b == spec_http1_lit()[pos])
            &&& (pos == 7 ==> (b == 0x30u8 || b == 0x31u8))
            &&& (pos == 8 ==> b == 0x20u8)
            &&& (pos == 9 ==> (0x31u8 <= b && b <= 0x39u8 && st_s.status_acc == ((b - 0x30u8) as int * 100)))
            &&& (pos == 10 ==> (0x30u8 <= b && b <= 0x39u8 && st_s.status_acc == (prev.status_acc as int + (b - 0x30u8) as int * 10)))
            &&& (pos == 11 ==> (0x30u8 <= b && b <= 0x39u8 && st_s.status_acc == (prev.status_acc as int + (b - 0x30u8) as int)))
            &&& (pos == 12 ==> ((b == 0x20u8 || b == 0x0du8) && st_s.status_acc == prev.status_acc))
            &&& (pos >= 13 ==> st_s.status_acc == prev.status_acc)
        })) by {
        reveal(spec_http_with_status);
    }
    assert(st_h.status_ok == st_s.status_ok
        && st_h.status_acc == st_s.status_acc
        && (st_s.phase != 0u8 ==> (st_h == st_s && !hdr_end_ev))
        && (st_s.phase == 0u8 ==> {
            &&& st_h.phase == 0u8
            &&& (hdr_end_ev ==> (
                !st_s.in_status_line
                    && st_s.empty_line_cr
                    && st_s.prev_was_cr
                    && b == 0x0au8
                    && st_h.found_hdr
                    && st_h.hdr_end == resp.len()
                    && (hdr_next_p == 1u8 || hdr_next_p == 11u8 || hdr_next_p == 12u8 || hdr_next_p == 13u8)
            ))
            &&& (!hdr_end_ev ==> (
                st_h.found_hdr == st_s.found_hdr
                    && st_h.hdr_end == st_s.hdr_end
                    && (st_h.prev_was_cr ==> b == 0x0du8)
                    && (st_h.empty_line_cr ==> (!st_h.in_status_line && st_s.at_line_start && b == 0x0du8))
                    && (st_h.at_line_start ==> (!st_h.in_status_line && st_s.prev_was_cr && b == 0x0au8))
            ))
        })) by {
        reveal(spec_http_hdr_step);
    }
    assert(st.status_ok == st_h.status_ok
        && st.status_acc == st_h.status_acc
        && st.found_hdr == st_h.found_hdr
        && st.hdr_end == st_h.hdr_end
        && (st_h.phase != 0u8 ==> st.phase != 0u8)
        && ((st_h.phase == 0u8 && hdr_end_ev) ==> st.phase == hdr_next_p)
        && ((st_h.phase == 0u8 && !hdr_end_ev) ==> st == st_h)) by {
        reveal(spec_http_chunk_step);
    }
    if st.status_ok && pos >= 10 && pos < 11 {
        assert(prefix.len() == 10);
        assert(prev.status_acc == ((resp[9] - 0x30u8) as int * 100));
    }
    if st.status_ok && pos >= 11 && pos < 12 {
        assert(prefix.len() == 11);
        assert(prev.status_acc == ((resp[9] - 0x30u8) as int * 100 + (resp[10] - 0x30u8) as int * 10));
    }
    if st.status_ok && pos >= 12 {
        assert(prefix.len() >= 12);
    }
}

/// Declarative soundness theorem for `spec_http_deframe(..., complete == true)`:
/// guarantees a well-formed HTTP/1.0 or HTTP/1.1 status line (`>= 200`), a valid
/// `\r\n\r\n` header terminator inside `resp`, no TE/CL smuggling conflict, and
/// consistent Content-Length / chunked / head-or-nodata framing.
pub proof fn lemma_spec_http_deframe_complete_sound(resp: Seq<u8>, is_head_req: bool)
    requires
        resp.len() <= MAX_HTTP_RESP_LEN,
        spec_http_deframe(resp, is_head_req).complete,
    ensures ({
        let f = spec_http_deframe(resp, is_head_req);
        let head_or_nodata = is_head_req || f.status_code == 204u16 || f.status_code == 304u16;
        &&& f.valid
        &&& resp.len() >= 12
        &&& 4 <= f.hdr_end <= resp.len()
        &&& resp[f.hdr_end as int - 4] == 0x0du8
        &&& resp[f.hdr_end as int - 3] == 0x0au8
        &&& resp[f.hdr_end as int - 2] == 0x0du8
        &&& resp[f.hdr_end as int - 1] == 0x0au8
        &&& (forall|k: int| 0 <= k < 7 ==> (#[trigger] resp[k]) == spec_http1_lit()[k])
        &&& (resp[7] == 0x30u8 || resp[7] == 0x31u8)
        &&& resp[8] == 0x20u8
        &&& (0x31u8 <= resp[9] && resp[9] <= 0x39u8)
        &&& (0x30u8 <= resp[10] && resp[10] <= 0x39u8)
        &&& (0x30u8 <= resp[11] && resp[11] <= 0x39u8)
        &&& f.status_code == ((resp[9] - 0x30u8) as int * 100 + (resp[10] - 0x30u8) as int * 10 + (resp[11] - 0x30u8) as int)
        &&& 200u16 <= f.status_code <= 999u16
        &&& (resp.len() >= 13 ==> (resp[12] == 0x20u8 || resp[12] == 0x0du8))
        &&& (head_or_nodata
            || f.is_chunked
            || (!f.is_chunked
                && f.has_content_length
                && f.content_length <= MAX_HTTP_RESP_LEN
                && (f.hdr_end as int) + (f.content_length as int) <= resp.len()
                && f.body_total_len == f.content_length
                && f.chunk_count == if f.content_length != 0 { 1usize } else { 0usize }))
    }),
{
    lemma_spec_http_run_sound(resp, is_head_req);
    reveal(spec_http_finalize);
}

} // verus!
