use vstd::prelude::*;

use crate::MAX_HEADER_BYTES;
#[cfg(verus_only)]
use crate::parse::spec_ascii_lower;

verus! {

/// Opaque compiler value barrier preventing LLVM from turning branchless bitwise
/// masks into secret-dependent conditional branches (`jcc`) or memory accesses.
#[verifier::external_body]
#[inline(always)]
pub fn ct_barrier_u8(v: u8) -> (out: u8)
    ensures
        out == v,
{
    core::hint::black_box(v)
}

proof fn lemma_u8_or_xor_zero(d: u8, ai: u8, bi: u8)
    ensures
        ((d | (ai ^ bi)) == 0u8) <==> (d == 0u8 && ai == bi),
{
    assert(((d | (ai ^ bi)) == 0u8) <==> (d == 0u8 && ai == bi)) by (bit_vector);
}

/// Constant-time 64-byte `X-Origin-Verify` shared-secret comparison.
///
/// Marked `#[inline(never)]` so `uws-x86-ct` formally verifies the emitted `x86_64`
/// machine code inside `BOOTX64.EFI` for absence of secret-dependent branches and
/// secret-dependent memory addresses.
#[inline(never)]
pub fn verify_origin_token_64_ct(provided: &[u8; 64], expected: &[u8; 64]) -> (eq: bool)
    ensures
        eq <==> (provided@ == expected@),
{
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < 64
        invariant
            0 <= i <= 64,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i ==> provided@[k] == expected@[k]),
        decreases 64 - i,
    {
        let prev = diff;
        let pi = provided[i];
        let ei = expected[i];
        proof {
            lemma_u8_or_xor_zero(prev, pi, ei);
        }
        // CT: prevent short-circuit branch in constant-time comparison.
        diff = ct_barrier_u8(prev | (pi ^ ei));
        i += 1;
    }
    proof {
        if diff == 0u8 {
            assert(provided@ =~= expected@);
        }
    }
    diff == 0
}

/// Verify an optional `X-Origin-Verify` header slice against the expected 64-byte
/// origin secret, always invoking [`verify_origin_token_64_ct`] and scrubbing the
/// temporary stack copy before returning.
pub fn verify_origin_token_ct(provided: Option<&[u8]>, expected: &[u8; 64]) -> (ok: bool)
    ensures
        ok <==> (provided matches Some(p) && p@ == expected@),
{
    let mut buf = [0u8; 64];
    let len_ok = match provided {
        Some(p) => {
            if p.len() == 64 {
                let mut i: usize = 0;
                while i < 64
                    invariant
                        0 <= i <= 64,
                        p@.len() == 64,
                        forall|k: int| 0 <= k < i ==> buf@[k] == p@[k],
                    decreases 64 - i,
                {
                    buf[i] = p[i];
                    i += 1;
                }
                true
            } else {
                false
            }
        }
        None => false,
    };
    let bytes_eq = verify_origin_token_64_ct(&buf, expected);
    proof {
        if len_ok {
            if let Some(p) = provided {
                assert(buf@ =~= p@);
            }
        }
    }
    let res = bytes_eq && len_ok;
    let mut z: usize = 0;
    while z < 64
        invariant
            0 <= z <= 64,
        decreases 64 - z,
    {
        // CT: prevent compiler eliding secret zeroization.
        buf[z] = ct_barrier_u8(0u8);
        z += 1;
    }
    res
}

/// Opaque compiler value barrier for `usize` values.
#[verifier::external_body]
#[inline(always)]
pub fn ct_barrier_usize(v: usize) -> (out: usize)
    ensures
        out == v,
{
    core::hint::black_box(v)
}

#[inline(always)]
fn ct_eq_u8(a: u8, b: u8) -> (out: u8)
    ensures
        out <= 1u8,
        (out == 1u8) <==> (a == b),
{
    let d: u16 = (a ^ b) as u16;
    let s: u16 = d + 0xffu16;
    proof {
        assert((s >> 8u16) <= 1u16) by (bit_vector)
            requires s == (((a ^ b) as u16 + 0xffu16) as u16);
    }
    // CT: prevent secret-dependent branch or compiler folding.
    let nz: u8 = ct_barrier_u8((s >> 8u16) as u8);
    // CT: prevent secret-dependent branch or compiler folding.
    let out: u8 = ct_barrier_u8(1u8 ^ nz);
    proof {
        assert(out <= 1u8 && ((out == 1u8) <==> (a == b))) by (bit_vector)
            requires
                out == (1u8 ^ (((((a ^ b) as u16 + 0xffu16) as u16) >> 8u16) as u8));
    }
    out
}

#[inline(always)]
fn ct_lt_u8(a: u8, b: u8) -> (out: u8)
    ensures
        out <= 1u8,
        (out == 1u8) <==> (a < b),
{
    let diff: u16 = (a as u16).wrapping_sub(b as u16);
    proof {
        assert((diff >> 15u16) <= 1u16) by (bit_vector)
            requires diff == ((a as u16).wrapping_sub(b as u16));
    }
    // CT: prevent short-circuit branch in constant-time comparison.
    let out = ct_barrier_u8((diff >> 15u16) as u8);
    proof {
        assert(out <= 1u8 && ((out == 1u8) <==> (a < b))) by (bit_vector)
            requires out == ((((a as u16).wrapping_sub(b as u16)) >> 15u16) as u8);
    }
    out
}

#[inline(always)]
fn ct_not1(a: u8) -> (out: u8)
    requires
        a <= 1u8,
    ensures
        out <= 1u8,
        (out == 1u8) <==> (a == 0u8),
{
    // CT: prevent secret-dependent branch or compiler folding.
    let out = ct_barrier_u8(1u8 ^ a);
    proof {
        assert(out <= 1u8 && ((out == 1u8) <==> (a == 0u8))) by (bit_vector)
            requires
                a <= 1u8,
                out == (1u8 ^ a);
    }
    out
}

#[inline(always)]
fn ct_and1(a: u8, b: u8) -> (out: u8)
    requires
        a <= 1u8,
        b <= 1u8,
    ensures
        out <= 1u8,
        (out == 1u8) <==> (a == 1u8 && b == 1u8),
{
    // CT: prevent secret-dependent branch or compiler folding.
    let out = ct_barrier_u8(a & b);
    proof {
        assert(out <= 1u8 && ((out == 1u8) <==> (a == 1u8 && b == 1u8))) by (bit_vector)
            requires
                a <= 1u8,
                b <= 1u8,
                out == (a & b);
    }
    out
}

#[inline(always)]
fn ct_or1(a: u8, b: u8) -> (out: u8)
    requires
        a <= 1u8,
        b <= 1u8,
    ensures
        out <= 1u8,
        (out == 1u8) <==> (a == 1u8 || b == 1u8),
{
    // CT: prevent secret-dependent branch or compiler folding.
    let out = ct_barrier_u8(a | b);
    proof {
        assert(out <= 1u8 && ((out == 1u8) <==> (a == 1u8 || b == 1u8))) by (bit_vector)
            requires
                a <= 1u8,
                b <= 1u8,
                out == (a | b);
    }
    out
}

#[inline(always)]
fn ct_le_u8(a: u8, b: u8) -> (out: u8)
    ensures
        out <= 1u8,
        (out == 1u8) <==> (a <= b),
{
    ct_not1(ct_lt_u8(b, a))
}

#[inline(always)]
fn ct_ge_u8(a: u8, b: u8) -> (out: u8)
    ensures
        out <= 1u8,
        (out == 1u8) <==> (a >= b),
{
    ct_not1(ct_lt_u8(a, b))
}

#[inline(always)]
fn ct_lt_usize_bounded(a: usize, b: usize) -> (out: u8)
    requires
        a <= 65536,
        b <= 65536,
    ensures
        out <= 1u8,
        (out == 1u8) <==> (a < b),
{
    let diff: u32 = (a as u32).wrapping_sub(b as u32);
    proof {
        assert((diff >> 31u32) <= 1u32) by (bit_vector)
            requires diff == ((a as u32).wrapping_sub(b as u32));
    }
    // CT: prevent short-circuit branch in constant-time comparison.
    let out = ct_barrier_u8((diff >> 31u32) as u8);
    proof {
        assert(out <= 1u8 && ((out == 1u8) <==> ((a as u32) < (b as u32)))) by (bit_vector)
            requires
                (a as u32) <= 65536u32,
                (b as u32) <= 65536u32,
                out == ((((a as u32).wrapping_sub(b as u32)) >> 31u32) as u8);
    }
    out
}

#[inline(always)]
fn ct_mask_u8(bit: u8) -> (out: u8)
    requires
        bit <= 1u8,
    ensures
        bit == 0u8 ==> out == 0u8,
        bit == 1u8 ==> out == 0xffu8,
{
    // CT: prevent compiler eliding secret zeroization.
    let out = 0u8.wrapping_sub(ct_barrier_u8(bit));
    proof {
        assert((bit == 0u8 ==> out == 0u8) && (bit == 1u8 ==> out == 0xffu8)) by (bit_vector)
            requires
                bit <= 1u8,
                out == 0u8.wrapping_sub(bit);
    }
    out
}

#[inline(always)]
fn ct_select_u8(bit: u8, a: u8, b: u8) -> (out: u8)
    requires
        bit <= 1u8,
    ensures
        out == if bit != 0u8 { a } else { b },
{
    let m = ct_mask_u8(bit);
    let out = (a & m) | (b & !m);
    proof {
        assert(out == if bit != 0u8 { a } else { b }) by (bit_vector)
            requires
                bit <= 1u8,
                m == 0u8.wrapping_sub(bit),
                out == ((a & m) | (b & !m));
    }
    out
}

#[inline(always)]
fn ct_select_usize(bit: u8, a: usize, b: usize) -> (out: usize)
    requires
        bit <= 1u8,
    ensures
        out == if bit != 0u8 { a } else { b },
{
    let a64 = a as u64;
    let b64 = b as u64;
    // CT: prevent secret-dependent branch or compiler folding.
    let m64: u64 = 0u64.wrapping_sub(ct_barrier_u8(bit) as u64);
    // CT: prevent branch on secret mask/selection.
    let sel64: u64 = ct_barrier_usize(((a64 & m64) | (b64 & !m64)) as usize) as u64;
    proof {
        assert(sel64 == if bit != 0u8 { a64 } else { b64 }) by (bit_vector)
            requires
                bit <= 1u8,
                m64 == 0u64.wrapping_sub(bit as u64),
                sel64 == ((a64 & m64) | (b64 & !m64));
    }
    sel64 as usize
}

pub open spec fn spec_is_crlfcrlf_at(s: Seq<u8>, i: int) -> bool {
    0 <= i && i + 4 <= s.len()
        && s[i] == 0x0du8 && s[i + 1] == 0x0au8 && s[i + 2] == 0x0du8 && s[i + 3] == 0x0au8
}

pub open spec fn spec_has_crlfcrlf(s: Seq<u8>) -> bool {
    exists|i: int| #[trigger] spec_is_crlfcrlf_at(s, i)
}

pub open spec fn spec_first_crlfcrlf(s: Seq<u8>) -> int
    recommends
        spec_has_crlfcrlf(s),
{
    choose|i: int|
        spec_is_crlfcrlf_at(s, i)
            && forall|j: int| 0 <= j < i ==> !spec_is_crlfcrlf_at(s, j)
}

pub open spec fn spec_xov_limit(s: Seq<u8>) -> int {
    if spec_has_crlfcrlf(s) {
        spec_first_crlfcrlf(s) + 4
    } else if s.len() >= MAX_HEADER_BYTES {
        s.len() as int
    } else {
        0
    }
}

pub open spec fn spec_is_ows(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8
}

pub open spec fn spec_xov_name_byte(pos: int) -> u8 {
    if pos == 0 {
        0x78u8 // 'x'
    } else if pos == 1 {
        0x2du8 // '-'
    } else if pos == 2 {
        0x6fu8 // 'o'
    } else if pos == 3 {
        0x72u8 // 'r'
    } else if pos == 4 {
        0x69u8 // 'i'
    } else if pos == 5 {
        0x67u8 // 'g'
    } else if pos == 6 {
        0x69u8 // 'i'
    } else if pos == 7 {
        0x6eu8 // 'n'
    } else if pos == 8 {
        0x2du8 // '-'
    } else if pos == 9 {
        0x76u8 // 'v'
    } else if pos == 10 {
        0x65u8 // 'e'
    } else if pos == 11 {
        0x72u8 // 'r'
    } else if pos == 12 {
        0x69u8 // 'i'
    } else if pos == 13 {
        0x66u8 // 'f'
    } else {
        0x79u8 // 'y'
    }
}

pub open spec fn spec_is_xov_header_prefix_at(
    s: Seq<u8>,
    line_start: int,
    name_start: int,
    colon_pos: int,
) -> bool {
    &&& 1 <= line_start
    &&& line_start <= name_start
    &&& name_start + 15 <= colon_pos
    &&& colon_pos < s.len()
    &&& s[line_start - 1] == 0x0au8
    &&& s[colon_pos] == 0x3au8
    &&& (forall|k: int| line_start <= k < name_start ==> spec_is_ows(#[trigger] s[k]))
    &&& (forall|k: int| 0 <= k < 15 ==> spec_ascii_lower(#[trigger] s[name_start + k]) == spec_xov_name_byte(k))
    &&& (forall|k: int| name_start + 15 <= k < colon_pos ==> spec_is_ows(#[trigger] s[k]))
}

/// True iff `s[line_start..=colon_pos]` begins an `X-Origin-Verify` header
/// (after an LF at `line_start - 1`, optional leading/trailing SP/HTAB around
/// the ASCII case-insensitive name `"x-origin-verify"`, followed by `:`).
pub open spec fn spec_is_xov_header_prefix(s: Seq<u8>, line_start: int, colon_pos: int) -> bool {
    exists|name_start: int| #[trigger] spec_is_xov_header_prefix_at(s, line_start, name_start, colon_pos)
}

/// True iff `s[colon_pos]` is the `:` terminating an `X-Origin-Verify` header name.
pub open spec fn spec_is_xov_header_colon(s: Seq<u8>, colon_pos: int) -> bool {
    exists|line_start: int| #[trigger] spec_is_xov_header_prefix(s, line_start, colon_pos)
}

/// True iff `s[idx]` is a non-CR/non-LF value byte of an `X-Origin-Verify` header line.
pub open spec fn spec_is_xov_value_byte(s: Seq<u8>, idx: int) -> bool {
    &&& 0 <= idx < s.len()
    &&& s[idx] != 0x0du8
    &&& s[idx] != 0x0au8
    &&& exists|line_start: int, colon_pos: int|
        #[trigger] spec_is_xov_header_prefix(s, line_start, colon_pos)
            && colon_pos < idx
            && (forall|k: int| line_start <= k < idx ==> (#[trigger] s[k]) != 0x0au8)
}

pub open spec fn spec_is_wf_xov_val_at(
    s: Seq<u8>,
    line_start: int,
    val_start: int,
    line_end: int,
    expected: Seq<u8>,
) -> bool {
    &&& line_start + 16 <= val_start
    &&& val_start + 64 <= line_end
    &&& expected.len() == 64
    &&& (forall|k: int| line_start + 16 <= k < val_start ==> spec_is_ows(#[trigger] s[k]))
    &&& (forall|k: int| 0 <= k < 64 ==> !spec_is_ows(#[trigger] s[val_start + k]) && s[val_start + k] == expected[k])
    &&& (forall|k: int| val_start + 64 <= k < line_end ==> spec_is_ows(#[trigger] s[k]))
}

/// True iff `s[line_start..line_end]` (delimited by `\r\n` on both sides) is a
/// strictly well-formed `X-Origin-Verify` header whose trimmed value equals `expected`.
pub open spec fn spec_is_wf_xov_line_eq(
    s: Seq<u8>,
    line_start: int,
    line_end: int,
    expected: Seq<u8>,
) -> bool {
    &&& 2 <= line_start
    &&& line_start + 15 < line_end
    &&& line_end + 2 <= s.len()
    &&& expected.len() == 64
    &&& s[line_start - 2] == 0x0du8
    &&& s[line_start - 1] == 0x0au8
    &&& s[line_end] == 0x0du8
    &&& s[line_end + 1] == 0x0au8
    &&& forall|k: int| line_start <= k < line_end ==> (#[trigger] s[k]) != 0x0au8 && s[k] != 0x0du8
    &&& forall|k: int| 0 <= k < 15 ==> spec_ascii_lower(#[trigger] s[line_start + k]) == spec_xov_name_byte(k)
    &&& s[line_start + 15] == 0x3au8
    &&& exists|val_start: int| #[trigger] spec_is_wf_xov_val_at(s, line_start, val_start, line_end, expected)
}

proof fn lemma_xov_prefix_no_lf(s: Seq<u8>, ls: int, cp: int)
    requires
        spec_is_xov_header_prefix(s, ls, cp),
    ensures
        forall|k: int| ls <= k <= cp ==> s[k] != 0x0au8,
{
    let ns = choose|ns: int| #[trigger] spec_is_xov_header_prefix_at(s, ls, ns, cp);
    assert forall|k: int| ls <= k <= cp implies s[k] != 0x0au8 by {
        if k < ns {
            assert(spec_is_ows(s[k]));
        } else if k < ns + 15 {
            let off = k - ns;
            assert(s[ns + off] == s[k]);
            assert(spec_ascii_lower(s[ns + off]) == spec_xov_name_byte(off));
            assert(spec_xov_name_byte(off) != 0x0au8);
        } else if k < cp {
            assert(spec_is_ows(s[k]));
        } else {
            assert(s[cp] == 0x3au8);
        }
    }
}

/// Declarative authentication predicate for `authenticate_and_redact_origin_verify_ct`.
pub open spec fn spec_xov_authenticated_at(
    hdr: Seq<u8>,
    line_start: int,
    line_end: int,
    expected: Seq<u8>,
) -> bool {
    &&& spec_is_wf_xov_line_eq(hdr, line_start, line_end, expected)
    &&& forall|cp: int| #[trigger] spec_is_xov_header_colon(hdr, cp) ==> cp == line_start + 15
}

pub open spec fn spec_xov_authenticated_ls(
    hdr: Seq<u8>,
    line_start: int,
    expected: Seq<u8>,
) -> bool {
    exists|line_end: int| #[trigger] spec_xov_authenticated_at(hdr, line_start, line_end, expected)
}

pub open spec fn spec_xov_authenticated(s: Seq<u8>, expected: Seq<u8>) -> bool {
    let lim = spec_xov_limit(s);
    let hdr = s.subrange(0, lim);
    &&& spec_has_crlfcrlf(s)
    &&& exists|line_start: int| #[trigger] spec_xov_authenticated_ls(hdr, line_start, expected)
}

/// Pure-ALU lookup of `b"x-origin-verify"[pos]` without secret-indexed loads.
#[inline(always)]
fn xov_name_byte_ct(pos: u8) -> (b: u8)
    ensures
        pos < 15u8 ==> b == spec_xov_name_byte(pos as int),
{
    let m0 = ct_mask_u8(ct_eq_u8(pos, 0));
    let m1 = ct_mask_u8(ct_eq_u8(pos, 1));
    let m2 = ct_mask_u8(ct_eq_u8(pos, 2));
    let m3 = ct_mask_u8(ct_eq_u8(pos, 3));
    let m4 = ct_mask_u8(ct_eq_u8(pos, 4));
    let m5 = ct_mask_u8(ct_eq_u8(pos, 5));
    let m6 = ct_mask_u8(ct_eq_u8(pos, 6));
    let m7 = ct_mask_u8(ct_eq_u8(pos, 7));
    let m8 = ct_mask_u8(ct_eq_u8(pos, 8));
    let m9 = ct_mask_u8(ct_eq_u8(pos, 9));
    let m10 = ct_mask_u8(ct_eq_u8(pos, 10));
    let m11 = ct_mask_u8(ct_eq_u8(pos, 11));
    let m12 = ct_mask_u8(ct_eq_u8(pos, 12));
    let m13 = ct_mask_u8(ct_eq_u8(pos, 13));
    let m14 = ct_mask_u8(ct_eq_u8(pos, 14));
    let b = (m0 & 0x78u8)
        | (m1 & 0x2du8)
        | (m2 & 0x6fu8)
        | (m3 & 0x72u8)
        | (m4 & 0x69u8)
        | (m5 & 0x67u8)
        | (m6 & 0x69u8)
        | (m7 & 0x6eu8)
        | (m8 & 0x2du8)
        | (m9 & 0x76u8)
        | (m10 & 0x65u8)
        | (m11 & 0x72u8)
        | (m12 & 0x69u8)
        | (m13 & 0x66u8)
        | (m14 & 0x79u8);
    proof {
        if pos < 15u8 {
            assert(b == spec_xov_name_byte(pos as int)) by (bit_vector)
                requires
                    pos < 15u8,
                    m0 == if pos == 0u8 { 0xffu8 } else { 0u8 },
                    m1 == if pos == 1u8 { 0xffu8 } else { 0u8 },
                    m2 == if pos == 2u8 { 0xffu8 } else { 0u8 },
                    m3 == if pos == 3u8 { 0xffu8 } else { 0u8 },
                    m4 == if pos == 4u8 { 0xffu8 } else { 0u8 },
                    m5 == if pos == 5u8 { 0xffu8 } else { 0u8 },
                    m6 == if pos == 6u8 { 0xffu8 } else { 0u8 },
                    m7 == if pos == 7u8 { 0xffu8 } else { 0u8 },
                    m8 == if pos == 8u8 { 0xffu8 } else { 0u8 },
                    m9 == if pos == 9u8 { 0xffu8 } else { 0u8 },
                    m10 == if pos == 10u8 { 0xffu8 } else { 0u8 },
                    m11 == if pos == 11u8 { 0xffu8 } else { 0u8 },
                    m12 == if pos == 12u8 { 0xffu8 } else { 0u8 },
                    m13 == if pos == 13u8 { 0xffu8 } else { 0u8 },
                    m14 == if pos == 14u8 { 0xffu8 } else { 0u8 },
                    b == ((m0 & 0x78u8)
                        | (m1 & 0x2du8)
                        | (m2 & 0x6fu8)
                        | (m3 & 0x72u8)
                        | (m4 & 0x69u8)
                        | (m5 & 0x67u8)
                        | (m6 & 0x69u8)
                        | (m7 & 0x6eu8)
                        | (m8 & 0x2du8)
                        | (m9 & 0x76u8)
                        | (m10 & 0x65u8)
                        | (m11 & 0x72u8)
                        | (m12 & 0x69u8)
                        | (m13 & 0x66u8)
                        | (m14 & 0x79u8));
        }
    }
    b
}

/// Helper lemma: proves a byte in `hdr` at `idx` is NOT an `X-Origin-Verify`
/// value byte given the scanner state immediately before `idx`.
proof fn lemma_xov_not_value_byte_step(
    hdr: Seq<u8>,
    idx: int,
    prev_state: u8,
    cur_line_start: int,
    cur_name_start: int,
    cur_colon_pos: int,
    prev_name_pos: u8,
)
    requires
        0 <= idx < hdr.len(),
        hdr[idx] != 0x0du8,
        hdr[idx] != 0x0au8,
        prev_state == 0u8 || prev_state == 1u8 || prev_state == 2u8 || prev_state == 3u8 || prev_state == 8u8,
        prev_state == 0u8 ==> (forall|k: int| 0 <= k < idx ==> hdr[k] != 0x0au8),
        prev_state != 0u8 ==> (1 <= cur_line_start <= idx && hdr[cur_line_start - 1] == 0x0au8 && (forall|k: int| cur_line_start <= k < idx ==> hdr[k] != 0x0au8)),
        prev_state == 1u8 ==> (forall|k: int| cur_line_start <= k < idx ==> spec_is_ows(#[trigger] hdr[k])),
        prev_state == 2u8 ==> (
            cur_line_start <= cur_name_start < idx
                && 1 <= prev_name_pos <= 15u8
                && cur_name_start + (prev_name_pos as int) == idx
                && (forall|k: int| cur_line_start <= k < cur_name_start ==> spec_is_ows(#[trigger] hdr[k]))
                && (forall|k: int| 0 <= k < prev_name_pos as int ==> spec_ascii_lower(#[trigger] hdr[cur_name_start + k]) == spec_xov_name_byte(k))
        ),
        prev_state == 3u8 ==> (
            cur_line_start <= cur_name_start
                && cur_name_start + 15 < idx
                && (forall|k: int| cur_line_start <= k < cur_name_start ==> spec_is_ows(#[trigger] hdr[k]))
                && (forall|k: int| 0 <= k < 15 ==> spec_ascii_lower(#[trigger] hdr[cur_name_start + k]) == spec_xov_name_byte(k))
                && (forall|k: int| cur_name_start + 15 <= k < idx ==> spec_is_ows(#[trigger] hdr[k]))
        ),
        prev_state == 8u8 ==> (forall|cp: int| cur_line_start <= cp < hdr.len() ==> !#[trigger] spec_is_xov_header_prefix(hdr, cur_line_start, cp)),
    ensures
        !spec_is_xov_value_byte(hdr, idx),
{
    if spec_is_xov_value_byte(hdr, idx) {
        let (ls, cp) = choose|ls: int, cp: int|
            #[trigger] spec_is_xov_header_prefix(hdr, ls, cp)
                && cp < idx
                && (forall|kk: int| ls <= kk < idx ==> hdr[kk] != 0x0au8);
        assert(prev_state != 0u8) by {
            assert(hdr[ls - 1] == 0x0au8);
            assert(0 <= ls - 1 < idx);
        }
        assert(ls == cur_line_start) by {
            lemma_xov_prefix_no_lf(hdr, ls, cp);
            if ls < cur_line_start {
                assert(ls <= cur_line_start - 1 <= cp);
                assert(hdr[cur_line_start - 1] == 0x0au8);
            } else if ls > cur_line_start {
                assert(cur_line_start <= ls - 1 < cp);
                assert(hdr[ls - 1] == 0x0au8);
            }
        }
        assert(prev_state != 8u8);
        assert(prev_state != 1u8) by {
            assert(cp < idx && !spec_is_ows(hdr[cp]));
        }
        let ns = choose|ns: int| #[trigger] spec_is_xov_header_prefix_at(hdr, ls, ns, cp);
        if prev_state == 2u8 {
            assert(cur_name_start == ns) by {
                if cur_name_start < ns {
                    assert(spec_is_ows(hdr[cur_name_start]));
                    assert(hdr[cur_name_start + 0] == hdr[cur_name_start]);
                    assert(spec_ascii_lower(hdr[cur_name_start + 0]) == spec_xov_name_byte(0));
                } else if cur_name_start > ns {
                    assert(spec_is_ows(hdr[ns]));
                    assert(hdr[ns + 0] == hdr[ns]);
                    assert(spec_ascii_lower(hdr[ns + 0]) == spec_xov_name_byte(0));
                }
            }
            assert(ns + 15 <= cp < idx);
            assert(false);
        } else {
            assert(prev_state == 3u8);
            assert(cur_name_start == ns) by {
                if cur_name_start < ns {
                    assert(spec_is_ows(hdr[cur_name_start]));
                    assert(hdr[cur_name_start + 0] == hdr[cur_name_start]);
                    assert(spec_ascii_lower(hdr[cur_name_start + 0]) == spec_xov_name_byte(0));
                } else if cur_name_start > ns {
                    assert(spec_is_ows(hdr[ns]));
                    assert(hdr[ns + 0] == hdr[ns]);
                    assert(spec_ascii_lower(hdr[ns + 0]) == spec_xov_name_byte(0));
                }
            }
            assert(spec_is_ows(hdr[cp]));
            assert(hdr[cp] == 0x3au8);
            assert(false);
        }
    }
}

/// Helper lemma: proves a colon at `idx` in `hdr` is NOT an `X-Origin-Verify`
/// header colon unless the scanner is in `ST_NAME_MATCH` (pos==15) or `ST_NAME_TRAIL_WS`.
proof fn lemma_xov_not_header_colon_step(
    hdr: Seq<u8>,
    idx: int,
    prev_state: u8,
    cur_line_start: int,
    cur_name_start: int,
    cur_colon_pos: int,
    prev_name_pos: u8,
)
    requires
        0 <= idx < hdr.len(),
        hdr[idx] == 0x3au8,
        !(prev_state == 2u8 && prev_name_pos == 15u8),
        prev_state != 3u8,
        prev_state <= 8u8,
        prev_state == 0u8 ==> (forall|k: int| 0 <= k < idx ==> hdr[k] != 0x0au8),
        prev_state != 0u8 ==> (1 <= cur_line_start <= idx && hdr[cur_line_start - 1] == 0x0au8 && (forall|k: int| cur_line_start <= k < idx ==> hdr[k] != 0x0au8)),
        prev_state == 1u8 ==> (forall|k: int| cur_line_start <= k < idx ==> spec_is_ows(#[trigger] hdr[k])),
        prev_state == 2u8 ==> (
            cur_line_start <= cur_name_start < idx
                && 1 <= prev_name_pos <= 15u8
                && cur_name_start + (prev_name_pos as int) == idx
                && (forall|k: int| cur_line_start <= k < cur_name_start ==> spec_is_ows(#[trigger] hdr[k]))
                && (forall|k: int| 0 <= k < prev_name_pos as int ==> spec_ascii_lower(#[trigger] hdr[cur_name_start + k]) == spec_xov_name_byte(k))
        ),
        (prev_state == 4u8 || prev_state == 5u8 || prev_state == 6u8 || prev_state == 7u8) ==> (
            cur_line_start <= cur_colon_pos < idx
                && hdr[cur_colon_pos] == 0x3au8
        ),
        prev_state == 8u8 ==> (forall|cp: int| cur_line_start <= cp < hdr.len() ==> !#[trigger] spec_is_xov_header_prefix(hdr, cur_line_start, cp)),
    ensures
        !spec_is_xov_header_colon(hdr, idx),
{
    if spec_is_xov_header_colon(hdr, idx) {
        let ls = choose|ls: int| #[trigger] spec_is_xov_header_prefix(hdr, ls, idx);
        assert(prev_state != 0u8) by {
            assert(hdr[ls - 1] == 0x0au8);
        }
        assert(ls == cur_line_start) by {
            lemma_xov_prefix_no_lf(hdr, ls, idx);
            if ls < cur_line_start {
                assert(ls <= cur_line_start - 1 <= idx);
                assert(hdr[cur_line_start - 1] == 0x0au8);
            } else if ls > cur_line_start {
                assert(cur_line_start <= ls - 1 < idx);
                assert(hdr[ls - 1] == 0x0au8);
            }
        }
        assert(prev_state != 8u8);
        let ns = choose|ns: int| #[trigger] spec_is_xov_header_prefix_at(hdr, ls, ns, idx);
        if prev_state == 1u8 {
            assert(cur_line_start <= ns && ns + 15 <= idx);
            assert(spec_is_ows(hdr[ns]));
            assert(hdr[ns + 0] == hdr[ns]);
            assert(spec_ascii_lower(hdr[ns + 0]) == spec_xov_name_byte(0));
            assert(false);
        }
        if prev_state == 2u8 {
            assert(cur_name_start == ns) by {
                if cur_name_start < ns {
                    assert(spec_is_ows(hdr[cur_name_start]));
                    assert(hdr[cur_name_start + 0] == hdr[cur_name_start]);
                    assert(spec_ascii_lower(hdr[cur_name_start + 0]) == spec_xov_name_byte(0));
                } else if cur_name_start > ns {
                    assert(spec_is_ows(hdr[ns]));
                    assert(hdr[ns + 0] == hdr[ns]);
                    assert(spec_ascii_lower(hdr[ns + 0]) == spec_xov_name_byte(0));
                }
            }
            assert(prev_name_pos < 15u8);
            assert(idx == ns + (prev_name_pos as int));
            assert(spec_ascii_lower(hdr[ns + prev_name_pos as int]) == spec_xov_name_byte(prev_name_pos as int));
            assert(hdr[idx] == 0x3au8);
            assert(false);
        } else {
            assert(hdr[cur_colon_pos] == 0x3au8);
            if cur_colon_pos < ns {
                assert(spec_is_ows(hdr[cur_colon_pos]));
            } else if cur_colon_pos < ns + 15 {
                let k0 = cur_colon_pos - ns;
                assert(hdr[ns + k0] == hdr[cur_colon_pos]);
                assert(spec_ascii_lower(hdr[ns + k0]) == spec_xov_name_byte(k0));
            } else {
                assert(spec_is_ows(hdr[cur_colon_pos]));
            }
            assert(false);
        }
    }
}

/// Helper lemma: proves entering `ST_OTHER_LINE` on byte `hdr[idx]` rules out
/// any `X-Origin-Verify` header prefix starting at `cur_line_start`.
proof fn lemma_enter_other_line_no_xov_prefix(
    hdr: Seq<u8>,
    idx: int,
    prev_state: u8,
    cur_line_start: int,
    cur_name_start: int,
    prev_name_pos: u8,
)
    requires
        0 <= idx < hdr.len(),
        hdr[idx] != 0x0au8,
        prev_state == 1u8 || prev_state == 2u8 || prev_state == 3u8,
        1 <= cur_line_start <= idx,
        hdr[cur_line_start - 1] == 0x0au8,
        prev_state == 1u8 ==> (
            (forall|k: int| cur_line_start <= k < idx ==> spec_is_ows(#[trigger] hdr[k]))
                && !spec_is_ows(hdr[idx])
                && !(hdr[idx] != 0x0du8 && spec_ascii_lower(hdr[idx]) == 0x78u8)
        ),
        prev_state == 2u8 ==> (
            cur_line_start <= cur_name_start < idx
                && 1 <= prev_name_pos <= 15u8
                && cur_name_start + (prev_name_pos as int) == idx
                && (forall|k: int| cur_line_start <= k < cur_name_start ==> spec_is_ows(#[trigger] hdr[k]))
                && (forall|k: int| 0 <= k < prev_name_pos as int ==> spec_ascii_lower(#[trigger] hdr[cur_name_start + k]) == spec_xov_name_byte(k))
                && (prev_name_pos < 15u8 ==> !(hdr[idx] != 0x0du8 && spec_ascii_lower(hdr[idx]) == spec_xov_name_byte(prev_name_pos as int)))
                && (prev_name_pos == 15u8 ==> (hdr[idx] != 0x3au8 && !spec_is_ows(hdr[idx])))
        ),
        prev_state == 3u8 ==> (
            cur_line_start <= cur_name_start
                && cur_name_start + 15 < idx
                && (forall|k: int| cur_line_start <= k < cur_name_start ==> spec_is_ows(#[trigger] hdr[k]))
                && (forall|k: int| 0 <= k < 15 ==> spec_ascii_lower(#[trigger] hdr[cur_name_start + k]) == spec_xov_name_byte(k))
                && (forall|k: int| cur_name_start + 15 <= k < idx ==> spec_is_ows(#[trigger] hdr[k]))
                && !spec_is_ows(hdr[idx])
                && hdr[idx] != 0x3au8
        ),
    ensures
        forall|cp: int| cur_line_start <= cp < hdr.len() ==> !#[trigger] spec_is_xov_header_prefix(hdr, cur_line_start, cp),
{
    assert forall|cp: int| cur_line_start <= cp < hdr.len() implies !#[trigger] spec_is_xov_header_prefix(hdr, cur_line_start, cp) by {
        if spec_is_xov_header_prefix(hdr, cur_line_start, cp) {
            let ns = choose|ns: int| #[trigger] spec_is_xov_header_prefix_at(hdr, cur_line_start, ns, cp);
            if prev_state == 1u8 {
                if ns < idx {
                    assert(spec_is_ows(hdr[ns]));
                    assert(hdr[ns + 0] == hdr[ns]);
                    assert(spec_ascii_lower(hdr[ns + 0]) == spec_xov_name_byte(0));
                } else if ns > idx {
                    assert(spec_is_ows(hdr[idx]));
                } else {
                    assert(hdr[idx + 0] == hdr[idx]);
                    assert(spec_ascii_lower(hdr[idx + 0]) == spec_xov_name_byte(0));
                }
                assert(false);
            } else {
                assert(cur_name_start == ns) by {
                    if cur_name_start < ns {
                        assert(spec_is_ows(hdr[cur_name_start]));
                        assert(hdr[cur_name_start + 0] == hdr[cur_name_start]);
                        assert(spec_ascii_lower(hdr[cur_name_start + 0]) == spec_xov_name_byte(0));
                    } else if cur_name_start > ns {
                        assert(spec_is_ows(hdr[ns]));
                        assert(hdr[ns + 0] == hdr[ns]);
                        assert(spec_ascii_lower(hdr[ns + 0]) == spec_xov_name_byte(0));
                    }
                }
                if prev_state == 2u8 {
                    if prev_name_pos < 15u8 {
                        assert(hdr[ns + prev_name_pos as int] == hdr[idx]);
                        assert(spec_ascii_lower(hdr[ns + prev_name_pos as int]) == spec_xov_name_byte(prev_name_pos as int));
                        assert(spec_xov_name_byte(prev_name_pos as int) != 0x0du8);
                    } else {
                        assert(ns + 15 == idx);
                        if idx < cp {
                            assert(spec_is_ows(hdr[idx]));
                        } else {
                            assert(hdr[idx] == 0x3au8);
                        }
                    }
                } else {
                    assert(ns + 15 < idx);
                    if idx < cp {
                        assert(spec_is_ows(hdr[idx]));
                    } else if idx == cp {
                        assert(hdr[idx] == 0x3au8);
                    } else {
                        assert(hdr[cp] == 0x3au8);
                        assert(spec_is_ows(hdr[cp]));
                    }
                }
                assert(false);
            }
        }
    }
}

#[verifier::opaque]
pub open spec fn spec_xov_first_wf_inv(
    hdr: Seq<u8>,
    limit: int,
    i: int,
    xov_count: u8,
    cur_line_wf: u8,
    seen_colon: int,
    wf_line_start: int,
    wf_line_end: int,
    wf_val_start: int,
    tok: Seq<u8>,
) -> bool {
    &&& xov_count >= 1u8
    &&& cur_line_wf == 0u8
    &&& 2 <= wf_line_start
    &&& wf_line_start + 15 < wf_line_end
    &&& wf_line_end + 2 <= i
    &&& wf_line_end + 2 <= limit
    &&& seen_colon == wf_line_start + 15
    &&& hdr[wf_line_start - 2] == 0x0du8
    &&& hdr[wf_line_start - 1] == 0x0au8
    &&& hdr[wf_line_end] == 0x0du8
    &&& hdr[wf_line_end + 1] == 0x0au8
    &&& (forall|k: int| wf_line_start <= k < wf_line_end ==> (#[trigger] hdr[k]) != 0x0au8 && hdr[k] != 0x0du8)
    &&& (forall|k: int| 0 <= k < 15 ==> spec_ascii_lower(#[trigger] hdr[wf_line_start + k]) == spec_xov_name_byte(k))
    &&& hdr[wf_line_start + 15] == 0x3au8
    &&& wf_line_start + 16 <= wf_val_start
    &&& wf_val_start + 64 <= wf_line_end
    &&& (forall|k: int| wf_line_start + 16 <= k < wf_val_start ==> spec_is_ows(#[trigger] hdr[k]))
    &&& (forall|k: int| 0 <= k < 64 ==> !spec_is_ows(#[trigger] hdr[wf_val_start + k]) && tok[k] == hdr[wf_val_start + k])
    &&& (forall|k: int| wf_val_start + 64 <= k < wf_line_end ==> spec_is_ows(#[trigger] hdr[k]))
}

#[verifier::opaque]
pub open spec fn spec_xov_wf_progress(
    hdr: Seq<u8>,
    ls: int,
    le: int,
    expected: Seq<u8>,
    i: int,
    first_xov_well_formed: u8,
    cur_line_wf: u8,
    cur_line_start: int,
    cur_colon_pos: int,
    val_bad: u8,
    state: u8,
    val_len: u8,
    prev_cr: u8,
) -> bool {
    if i >= le + 2 {
        first_xov_well_formed == 1u8
    } else {
        let vs = choose|vs: int| #[trigger] spec_is_wf_xov_val_at(hdr, ls, vs, le, expected);
        &&& cur_line_wf == 1u8
        &&& cur_line_start == ls
        &&& cur_colon_pos == ls + 15
        &&& val_bad == 0u8
        &&& (i <= vs ==> (state == 4u8 && val_len == 0u8))
        &&& (vs < i && i <= vs + 64 ==> (state == 5u8 && val_len as int == i - vs))
        &&& (vs + 64 < i && i <= le ==> ((state == 5u8 || state == 6u8) && val_len == 64u8))
        &&& (i == le + 1 ==> (state == 7u8 && val_len == 64u8 && prev_cr == 1u8))
    }
}

/// Constant-time, in-place `X-Origin-Verify` authentication and redaction over
/// a buffered HTTP/1.1 request in `buf[..len]` (`len <= 16384`).
///
/// * If `\r\n\r\n` has not yet arrived and `len < MAX_HEADER_BYTES`, leaves `buf`
///   untouched and returns `(0, false)`.
/// * Otherwise sets `limit` to the end of the first `\r\n\r\n` block (or `len`
///   when `len == MAX_HEADER_BYTES`), redacts EVERY non-`\r`/non-`\n` byte of
///   every `X-Origin-Verify` header value in `buf[..limit]` to `b'x'`, leaves
///   `buf[limit..]` untouched, and authenticates the token against
///   `expected_token` strictly requiring exactly one well-formed 64-byte header.
#[inline(never)]
#[verifier::rlimit(400)]
pub fn authenticate_and_redact_origin_verify_ct(
    buf: &mut [u8; 16384],
    len: usize,
    expected_token: &[u8; 64],
) -> (res: (usize, bool))
    requires
        len <= 16384,
    ensures
        res.0 <= len,
        res.0 == spec_xov_limit(old(buf)@.subrange(0, len as int)),
        forall|idx: int| res.0 <= idx < 16384 ==> final(buf)@[idx] == old(buf)@[idx],
        res.0 > 0 ==> forall|idx: int| 0 <= idx < res.0 ==>
            final(buf)@[idx] == if spec_is_xov_value_byte(old(buf)@.subrange(0, res.0 as int), idx) {
                0x78u8
            } else {
                old(buf)@[idx]
            },
        res.1 ==> res.0 > 0,
        res.1 <==> spec_xov_authenticated(old(buf)@.subrange(0, len as int), expected_token@),
{
    let len: usize = if len <= MAX_HEADER_BYTES {
        len
    } else {
        MAX_HEADER_BYTES
    };
    let ghost orig_prefix: Seq<u8> = old(buf)@.subrange(0, len as int);
    let mut found_end: u8 = 0;
    let mut hdr_end_pos: usize = 0;
    if len >= 4 {
        let mut i: usize = 0;
        while i < len - 3
            invariant
                0 <= i <= len - 3,
                len <= 16384,
                orig_prefix =~= old(buf)@.subrange(0, len as int),
                found_end <= 1u8,
                hdr_end_pos <= len,
                found_end == 1u8 ==> hdr_end_pos >= 4,
                (found_end == 1u8) <==> (exists|j: int| 0 <= j < i && #[trigger] spec_is_crlfcrlf_at(orig_prefix, j)),
                found_end == 1u8 ==> {
                    let e = hdr_end_pos as int - 4;
                    &&& 0 <= e < i
                    &&& spec_is_crlfcrlf_at(orig_prefix, e)
                    &&& forall|j: int| 0 <= j < e ==> !spec_is_crlfcrlf_at(orig_prefix, j)
                },
                buf@ =~= old(buf)@,
            decreases (len - 3) - i,
        {
            let b0 = ct_eq_u8(buf[i], 0x0du8);
            let b1 = ct_eq_u8(buf[i + 1], 0x0au8);
            let b2 = ct_eq_u8(buf[i + 2], 0x0du8);
            let b3 = ct_eq_u8(buf[i + 3], 0x0au8);
            let is_end = ct_and1(ct_and1(b0, b1), ct_and1(b2, b3));
            let take = ct_and1(is_end, ct_not1(found_end));
            hdr_end_pos = ct_select_usize(take, i + 4, hdr_end_pos);
            found_end = ct_or1(found_end, is_end);
            proof {
                assert((is_end == 1u8) <==> spec_is_crlfcrlf_at(orig_prefix, i as int));
            }
            i += 1;
        }
    }
    let fallback_limit: usize = if len >= MAX_HEADER_BYTES { len } else { 0 };
    let limit = ct_select_usize(found_end, hdr_end_pos, fallback_limit);
    let ghost hdr: Seq<u8> = old(buf)@.subrange(0, limit as int);
    proof {
        assert((found_end == 1u8) <==> spec_has_crlfcrlf(orig_prefix)) by {
            if len < 4 {
                assert(!spec_has_crlfcrlf(orig_prefix));
            } else if found_end == 1u8 {
                let e = hdr_end_pos as int - 4;
                assert(spec_is_crlfcrlf_at(orig_prefix, e));
            } else {
                assert forall|j: int| !spec_is_crlfcrlf_at(orig_prefix, j) by {
                    if 0 <= j && j + 4 <= orig_prefix.len() {
                        assert(0 <= j < (len - 3) as int);
                    }
                }
            }
        }
        if found_end == 1u8 {
            let e = hdr_end_pos as int - 4;
            let first = spec_first_crlfcrlf(orig_prefix);
            assert(e == first) by {
                if e < first {
                    assert(!spec_is_crlfcrlf_at(orig_prefix, e));
                } else if first < e {
                    assert(!spec_is_crlfcrlf_at(orig_prefix, first));
                }
            }
        }
        assert(limit as int == spec_xov_limit(orig_prefix));
    }

    const ST_REQ_LINE: u8 = 0;
    const ST_NAME_START: u8 = 1;
    const ST_NAME_MATCH: u8 = 2;
    const ST_NAME_TRAIL_WS: u8 = 3;
    const ST_VAL_LEAD_WS: u8 = 4;
    const ST_VAL_BODY: u8 = 5;
    const ST_VAL_TRAIL_WS: u8 = 6;
    const ST_VAL_CR: u8 = 7;
    const ST_OTHER_LINE: u8 = 8;

    let mut state: u8 = ST_REQ_LINE;
    let mut prev_cr: u8 = 0;
    let mut line_started_crlf: u8 = 0;
    let mut name_pos: u8 = 0;
    let mut name_had_ws: u8 = 0;
    let mut xov_count: u8 = 0;
    let mut cur_line_wf: u8 = 0;
    let mut val_len: u8 = 0;
    let mut val_bad: u8 = 0;
    let mut first_xov_well_formed: u8 = 0;
    let mut tok_buf = [0u8; 64];

    let ghost mut cur_line_start: int = 0;
    let ghost mut cur_name_start: int = 0;
    let ghost mut cur_colon_pos: int = 0;
    let ghost mut cur_val_start: int = 0;
    let ghost mut cur_val_end: int = 0;
    let ghost mut seen_colon: int = 0;
    let ghost mut wf_line_start: int = 0;
    let ghost mut wf_line_end: int = 0;
    let ghost mut wf_val_start: int = 0;

    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len <= 16384,
            limit <= len,
            orig_prefix =~= old(buf)@.subrange(0, len as int),
            hdr =~= old(buf)@.subrange(0, limit as int),
            found_end <= 1u8,
            (found_end == 1u8) <==> spec_has_crlfcrlf(orig_prefix),
            limit as int == spec_xov_limit(orig_prefix),
            found_end == 1u8 ==> hdr_end_pos >= 4,
            limit == if found_end == 1u8 { hdr_end_pos } else if len >= MAX_HEADER_BYTES { len } else { 0usize },
            state <= 8u8,
            prev_cr <= 1u8,
            line_started_crlf <= 1u8,
            name_pos <= 15u8,
            name_had_ws <= 1u8,
            xov_count <= 2u8,
            cur_line_wf <= 1u8,
            val_len <= 65u8,
            val_bad <= 1u8,
            first_xov_well_formed <= 1u8,
            tok_buf@.len() == 64,
            // Buffer framing invariants
            forall|idx: int| limit <= idx < 16384 ==> buf@[idx] == old(buf)@[idx],
            forall|idx: int| i <= idx < 16384 ==> buf@[idx] == old(buf)@[idx],
            forall|idx: int| 0 <= idx < i && idx < limit ==>
                buf@[idx] == if spec_is_xov_value_byte(hdr, idx) { 0x78u8 } else { old(buf)@[idx] },
            // Previous byte was CR (inside scoped region)
            i == 0 ==> prev_cr == 0u8,
            (i > 0 && i <= limit) ==> ((prev_cr == 1u8) <==> (hdr[i as int - 1] == 0x0du8)),
            // Request-line state
            (state == ST_REQ_LINE) <==> (forall|k: int| 0 <= k < i && k < limit ==> hdr[k] != 0x0au8),
            // After the first LF (scoped)
            (state != ST_REQ_LINE && i <= limit) ==> {
                &&& 1 <= cur_line_start <= i
                &&& hdr[cur_line_start - 1] == 0x0au8
                &&& forall|k: int| cur_line_start <= k < i ==> hdr[k] != 0x0au8
                &&& (line_started_crlf == 1u8) <==> (cur_line_start >= 2 && hdr[cur_line_start - 2] == 0x0du8)
            },
            // ST_NAME_START
            (state == ST_NAME_START && i <= limit) ==> {
                &&& forall|k: int| cur_line_start <= k < i ==> spec_is_ows(hdr[k])
                &&& (name_had_ws == 1u8) <==> (cur_line_start < i)
                &&& name_pos == 0u8
                &&& cur_line_wf == 0u8
                &&& val_len == 0u8
                &&& val_bad == 0u8
            },
            // ST_NAME_MATCH
            (state == ST_NAME_MATCH && i <= limit) ==> {
                &&& cur_line_start <= cur_name_start < i
                &&& 1 <= name_pos <= 15u8
                &&& cur_name_start + (name_pos as int) == i
                &&& forall|k: int| cur_line_start <= k < cur_name_start ==> spec_is_ows(hdr[k])
                &&& (name_had_ws == 1u8) <==> (cur_line_start < cur_name_start)
                &&& forall|k: int| 0 <= k < name_pos as int ==> spec_ascii_lower(hdr[cur_name_start + k]) == spec_xov_name_byte(k)
                &&& cur_line_wf == 0u8
                &&& val_len == 0u8
                &&& val_bad == 0u8
            },
            // ST_NAME_TRAIL_WS
            (state == ST_NAME_TRAIL_WS && i <= limit) ==> {
                &&& cur_line_start <= cur_name_start
                &&& cur_name_start + 15 < i
                &&& forall|k: int| cur_line_start <= k < cur_name_start ==> spec_is_ows(hdr[k])
                &&& forall|k: int| 0 <= k < 15 ==> spec_ascii_lower(hdr[cur_name_start + k]) == spec_xov_name_byte(k)
                &&& forall|k: int| cur_name_start + 15 <= k < i ==> spec_is_ows(hdr[k])
                &&& name_had_ws == 1u8
                &&& cur_line_wf == 0u8
                &&& val_len == 0u8
                &&& val_bad == 0u8
            },
            // Value states (ST_VAL_LEAD_WS ..= ST_VAL_CR)
            ((state == ST_VAL_LEAD_WS || state == ST_VAL_BODY || state == ST_VAL_TRAIL_WS || state == ST_VAL_CR) && i <= limit) ==> {
                &&& spec_is_xov_header_prefix(hdr, cur_line_start, cur_colon_pos)
                &&& cur_colon_pos < i
                &&& cur_line_start <= cur_name_start
                &&& cur_name_start + 15 <= cur_colon_pos
                &&& (forall|k: int| cur_line_start <= k < cur_name_start ==> spec_is_ows(hdr[k]))
                &&& (forall|k: int| 0 <= k < 15 ==> spec_ascii_lower(hdr[cur_name_start + k]) == spec_xov_name_byte(k))
                &&& (forall|k: int| cur_name_start + 15 <= k < cur_colon_pos ==> spec_is_ows(hdr[k]))
                &&& (name_had_ws == 0u8) <==> (cur_name_start == cur_line_start && cur_colon_pos == cur_line_start + 15)
                &&& xov_count >= 1u8
                &&& cur_line_wf == if (xov_count == 1u8 && line_started_crlf == 1u8 && name_had_ws == 0u8) { 1u8 } else { 0u8 }
                &&& (cur_line_wf == 1u8 ==> cur_colon_pos == seen_colon)
                &&& (state == ST_VAL_LEAD_WS ==> (
                    val_len == 0u8
                        && val_bad == 0u8
                        && (forall|k: int| cur_colon_pos + 1 <= k < i ==> spec_is_ows(#[trigger] hdr[k]) && hdr[k] != 0x0du8 && hdr[k] != 0x0au8)
                ))
                &&& (state == ST_VAL_BODY && val_bad == 0u8 ==> {
                    &&& cur_colon_pos + 1 <= cur_val_start
                    &&& cur_val_start < i
                    &&& (forall|k: int| cur_colon_pos + 1 <= k < cur_val_start ==> spec_is_ows(#[trigger] hdr[k]) && hdr[k] != 0x0du8 && hdr[k] != 0x0au8)
                    &&& (forall|k: int| cur_val_start <= k < i ==> !spec_is_ows(#[trigger] hdr[k]) && hdr[k] != 0x0du8 && hdr[k] != 0x0au8)
                    &&& (if i - cur_val_start <= 65 { val_len as int == i - cur_val_start } else { val_len == 65u8 })
                    &&& (cur_line_wf == 1u8 ==> forall|k: int| 0 <= k < (if val_len <= 64u8 { val_len as int } else { 64 }) ==> tok_buf@[k] == hdr[cur_val_start + k])
                })
                &&& (state == ST_VAL_TRAIL_WS && val_bad == 0u8 ==> {
                    &&& cur_colon_pos + 1 <= cur_val_start
                    &&& cur_val_start < cur_val_end < i
                    &&& (forall|k: int| cur_colon_pos + 1 <= k < cur_val_start ==> spec_is_ows(#[trigger] hdr[k]) && hdr[k] != 0x0du8 && hdr[k] != 0x0au8)
                    &&& (forall|k: int| cur_val_start <= k < cur_val_end ==> !spec_is_ows(#[trigger] hdr[k]) && hdr[k] != 0x0du8 && hdr[k] != 0x0au8)
                    &&& (forall|k: int| cur_val_end <= k < i ==> spec_is_ows(#[trigger] hdr[k]) && hdr[k] != 0x0du8 && hdr[k] != 0x0au8)
                    &&& (if cur_val_end - cur_val_start <= 65 { val_len as int == cur_val_end - cur_val_start } else { val_len == 65u8 })
                    &&& (cur_line_wf == 1u8 ==> forall|k: int| 0 <= k < (if val_len <= 64u8 { val_len as int } else { 64 }) ==> tok_buf@[k] == hdr[cur_val_start + k])
                })
                &&& (state == ST_VAL_CR && val_bad == 0u8 ==> {
                    &&& cur_colon_pos + 1 <= i - 1
                    &&& hdr[i as int - 1] == 0x0du8
                    &&& (val_len == 0u8 ==> forall|k: int| cur_colon_pos + 1 <= k < i - 1 ==> spec_is_ows(#[trigger] hdr[k]))
                    &&& (val_len > 0u8 ==> {
                        &&& cur_colon_pos + 1 <= cur_val_start
                        &&& cur_val_start < cur_val_end <= i - 1
                        &&& (forall|k: int| cur_colon_pos + 1 <= k < cur_val_start ==> spec_is_ows(#[trigger] hdr[k]))
                        &&& (forall|k: int| cur_val_start <= k < cur_val_end ==> !spec_is_ows(#[trigger] hdr[k]) && hdr[k] != 0x0du8 && hdr[k] != 0x0au8)
                        &&& (forall|k: int| cur_val_end <= k < i - 1 ==> spec_is_ows(#[trigger] hdr[k]))
                        &&& (if cur_val_end - cur_val_start <= 65 { val_len as int == cur_val_end - cur_val_start } else { val_len == 65u8 })
                        &&& (cur_line_wf == 1u8 ==> forall|k: int| 0 <= k < (if val_len <= 64u8 { val_len as int } else { 64 }) ==> tok_buf@[k] == hdr[cur_val_start + k])
                    })
                    &&& (forall|k: int| cur_colon_pos + 1 <= k < i - 1 ==> hdr[k] != 0x0du8 && hdr[k] != 0x0au8)
                })
            },
            // ST_OTHER_LINE: cannot be an X-Origin-Verify header prefix on this line
            (state == ST_OTHER_LINE && i <= limit) ==> {
                &&& cur_line_wf == 0u8
                &&& forall|cp: int| cur_line_start <= cp < hdr.len() ==> !#[trigger] spec_is_xov_header_prefix(hdr, cur_line_start, cp)
            },
            // X-Origin-Verify header count
            xov_count == 0u8 ==> forall|cp: int| 0 <= cp < i && cp < limit ==> !#[trigger] spec_is_xov_header_colon(hdr, cp),
            xov_count >= 1u8 ==> (0 <= seen_colon < i && seen_colon < limit && spec_is_xov_header_colon(hdr, seen_colon)),
            xov_count == 1u8 ==> forall|cp: int| 0 <= cp < i && cp < limit && #[trigger] spec_is_xov_header_colon(hdr, cp) ==> cp == seen_colon,
            xov_count == 2u8 ==> exists|cp2: int| 0 <= cp2 < i && cp2 < limit && #[trigger] spec_is_xov_header_colon(hdr, cp2) && cp2 != seen_colon,
            // Well-formed first X-Origin-Verify header capture
            first_xov_well_formed == 1u8 ==> spec_xov_first_wf_inv(
                hdr, limit as int, i as int, xov_count, cur_line_wf,
                seen_colon, wf_line_start, wf_line_end, wf_val_start, tok_buf@,
            ),
            // Completeness of first_xov_well_formed (tracks both in-progress and closed wf lines)
            forall|ls: int, le: int|
                0 <= ls && ls + 15 < le && le + 2 <= limit
                    && #[trigger] spec_is_wf_xov_line_eq(hdr, ls, le, expected_token@)
                    && xov_count == 1u8
                    && ls + 15 < i
                    ==> spec_xov_wf_progress(
                        hdr,
                        ls,
                        le,
                        expected_token@,
                        i as int,
                        first_xov_well_formed,
                        cur_line_wf,
                        cur_line_start,
                        cur_colon_pos,
                        val_bad,
                        state,
                        val_len,
                        prev_cr,
                    ),
            // Wait: if cur_line_wf == 0 && i >= limit, wait — handled by `le + 2 <= i`!
            // In fact, when xov_count == 1 and cur_line_wf == 0, if `hdr` has a wf line ending at or before `i`,
            // that line MUST have closed before `i`, setting `first_xov_well_formed = 1`.
            // Note: we cannot have `cur_line_wf == 1` if `le + 2 <= i` because `le + 1` is LF.
            (cur_line_wf == 1u8 && first_xov_well_formed == 1u8) ==> false,
        decreases len - i,
    {
        let b = buf[i];
        let in_scope = ct_lt_usize_bounded(i, limit);
        let is_cr = ct_eq_u8(b, 0x0du8);
        let is_lf = ct_eq_u8(b, 0x0au8);
        let is_ws = ct_or1(ct_eq_u8(b, 0x20u8), ct_eq_u8(b, 0x09u8));
        let is_colon = ct_eq_u8(b, 0x3au8);
        let non_crlf = ct_and1(ct_not1(is_cr), ct_not1(is_lf));
        let is_upper = ct_and1(ct_ge_u8(b, 0x41u8), ct_le_u8(b, 0x5au8));
        let b_low = ct_select_u8(is_upper, b.wrapping_add(32u8), b);

        let in_req = ct_eq_u8(state, ST_REQ_LINE);
        let in_ns = ct_eq_u8(state, ST_NAME_START);
        let in_nm = ct_eq_u8(state, ST_NAME_MATCH);
        let in_ntw = ct_eq_u8(state, ST_NAME_TRAIL_WS);
        let in_vlw = ct_eq_u8(state, ST_VAL_LEAD_WS);
        let in_vb = ct_eq_u8(state, ST_VAL_BODY);
        let in_vtw = ct_eq_u8(state, ST_VAL_TRAIL_WS);
        let in_vcr = ct_eq_u8(state, ST_VAL_CR);
        let in_xov_val = ct_or1(ct_or1(in_vlw, in_vb), ct_or1(in_vtw, in_vcr));

        let do_redact = ct_and1(ct_and1(in_scope, in_xov_val), non_crlf);
        buf[i] = ct_select_u8(do_redact, 0x78u8, b);

        let val_char_lead = ct_and1(ct_and1(in_vlw, non_crlf), ct_not1(is_ws));
        let val_char_body = ct_and1(ct_and1(in_vb, non_crlf), ct_not1(is_ws));
        let do_capture = ct_and1(
            ct_and1(in_scope, cur_line_wf),
            ct_and1(ct_or1(val_char_lead, val_char_body), ct_lt_u8(val_len, 64u8)),
        );
        let ghost prev_tok = tok_buf@;
        let mut k: usize = 0;
        while k < 64
            invariant
                0 <= k <= 64,
                do_capture <= 1u8,
                val_len <= 65u8,
                tok_buf@.len() == 64,
                prev_tok.len() == 64,
                forall|j: int| 0 <= j < k ==> tok_buf@[j] == if (do_capture == 1u8 && val_len as int == j) { b } else { prev_tok[j] },
                forall|j: int| k <= j < 64 ==> tok_buf@[j] == prev_tok[j],
                found_end == 1u8 ==> hdr_end_pos >= 4,
                limit == if found_end == 1u8 { hdr_end_pos } else if len >= MAX_HEADER_BYTES { len } else { 0usize },
                forall|idx: int| limit <= idx < 16384 ==> buf@[idx] == old(buf)@[idx],
                forall|idx: int| i + 1 <= idx < 16384 ==> buf@[idx] == old(buf)@[idx],
                forall|idx: int| 0 <= idx < i && idx < limit ==>
                    buf@[idx] == if spec_is_xov_value_byte(hdr, idx) { 0x78u8 } else { old(buf)@[idx] },
                i < limit ==> buf@[i as int] == if do_redact == 1u8 { 0x78u8 } else { old(buf)@[i as int] },
            decreases 64 - k,
        {
            let hit = ct_and1(do_capture, ct_eq_u8(val_len, k as u8));
            tok_buf[k] = ct_select_u8(hit, b, tok_buf[k]);
            k += 1;
        }

        // Handle LF line transition vs intra-line transition.
        let closing_xov_wf = ct_and1(
            ct_and1(ct_and1(in_scope, is_lf), ct_and1(in_vcr, prev_cr)),
            ct_and1(ct_and1(cur_line_wf, ct_not1(val_bad)), ct_eq_u8(val_len, 64u8)),
        );
        let ghost prev_state = state;
        let ghost prev_xov_count = xov_count;
        let ghost prev_cur_line_wf = cur_line_wf;
        let ghost prev_val_len = val_len;
        let ghost prev_val_bad = val_bad;
        let ghost prev_first_wf = first_xov_well_formed;
        let ghost prev_line_started_crlf = line_started_crlf;
        let ghost prev_name_had_ws = name_had_ws;
        let ghost prev_name_pos = name_pos;
        let ghost prev_prev_cr = prev_cr;

        first_xov_well_formed = ct_or1(first_xov_well_formed, closing_xov_wf);

        // ST_NAME_START transitions (non-LF)
        let ns_ws = ct_and1(in_ns, is_ws);
        let ns_match_x = ct_and1(
            ct_and1(in_ns, ct_not1(is_ws)),
            ct_and1(ct_not1(is_cr), ct_eq_u8(b_low, 0x78u8)),
        );
        let ns_next = ct_select_u8(
            ns_ws,
            ST_NAME_START,
            ct_select_u8(ns_match_x, ST_NAME_MATCH, ST_OTHER_LINE),
        );

        // ST_NAME_MATCH transitions (non-LF)
        let pos_lt_15 = ct_lt_u8(name_pos, 15u8);
        let pos_eq_15 = ct_eq_u8(name_pos, 15u8);
        let exp_ch = xov_name_byte_ct(name_pos);
        let nm_char_match = ct_and1(
            ct_and1(in_nm, pos_lt_15),
            ct_and1(ct_not1(is_cr), ct_eq_u8(b_low, exp_ch)),
        );
        let nm_colon_hit = ct_and1(ct_and1(in_nm, pos_eq_15), is_colon);
        let nm_ws_hit = ct_and1(ct_and1(in_nm, pos_eq_15), is_ws);
        let nm_next = ct_select_u8(
            nm_char_match,
            ST_NAME_MATCH,
            ct_select_u8(
                nm_colon_hit,
                ST_VAL_LEAD_WS,
                ct_select_u8(nm_ws_hit, ST_NAME_TRAIL_WS, ST_OTHER_LINE),
            ),
        );

        // ST_NAME_TRAIL_WS transitions (non-LF)
        let ntw_ws = ct_and1(in_ntw, is_ws);
        let ntw_colon_hit = ct_and1(in_ntw, is_colon);
        let ntw_next = ct_select_u8(
            ntw_ws,
            ST_NAME_TRAIL_WS,
            ct_select_u8(ntw_colon_hit, ST_VAL_LEAD_WS, ST_OTHER_LINE),
        );

        // Value state transitions (non-LF)
        let vlw_next = ct_select_u8(
            is_cr,
            ST_VAL_CR,
            ct_select_u8(is_ws, ST_VAL_LEAD_WS, ST_VAL_BODY),
        );
        let vb_next = ct_select_u8(
            is_cr,
            ST_VAL_CR,
            ct_select_u8(is_ws, ST_VAL_TRAIL_WS, ST_VAL_BODY),
        );
        let vtw_next = ct_select_u8(
            is_cr,
            ST_VAL_CR,
            ct_select_u8(is_ws, ST_VAL_TRAIL_WS, ST_VAL_BODY),
        );
        let vcr_next = ct_select_u8(is_cr, ST_VAL_CR, ST_VAL_BODY);

        let non_lf_state = ct_select_u8(
            in_req,
            ST_REQ_LINE,
            ct_select_u8(
                in_ns,
                ns_next,
                ct_select_u8(
                    in_nm,
                    nm_next,
                    ct_select_u8(
                        in_ntw,
                        ntw_next,
                        ct_select_u8(
                            in_vlw,
                            vlw_next,
                            ct_select_u8(
                                in_vb,
                                vb_next,
                                ct_select_u8(
                                    in_vtw,
                                    vtw_next,
                                    ct_select_u8(in_vcr, vcr_next, ST_OTHER_LINE),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let scoped_next_state = ct_select_u8(is_lf, ST_NAME_START, non_lf_state);
        state = ct_select_u8(in_scope, scoped_next_state, state);

        // Header-found event on ':' in ST_NAME_MATCH or ST_NAME_TRAIL_WS (when non-LF)
        let xov_hdr_hit = ct_and1(
            ct_and1(in_scope, ct_not1(is_lf)),
            ct_or1(nm_colon_hit, ntw_colon_hit),
        );
        let inc_xov = ct_select_u8(ct_lt_u8(xov_count, 2u8), xov_count + 1, 2u8);
        let next_xov_count = ct_select_u8(xov_hdr_hit, inc_xov, xov_count);

        // Update name_pos (bounded <= 15)
        let nm_inc_pos = ct_select_u8(pos_lt_15, name_pos.wrapping_add(1), 15u8);
        let non_lf_name_pos = ct_select_u8(
            ns_match_x,
            1u8,
            ct_select_u8(nm_char_match, nm_inc_pos, 0u8),
        );
        let scoped_name_pos = ct_select_u8(is_lf, 0u8, non_lf_name_pos);
        name_pos = ct_select_u8(in_scope, scoped_name_pos, name_pos);

        // Update name_had_ws & line_started_crlf
        let non_lf_name_had_ws = ct_or1(name_had_ws, ct_or1(ns_ws, nm_ws_hit));
        let scoped_name_had_ws = ct_select_u8(is_lf, 0u8, non_lf_name_had_ws);
        name_had_ws = ct_select_u8(in_scope, scoped_name_had_ws, name_had_ws);

        let scoped_line_started = ct_select_u8(is_lf, prev_cr, line_started_crlf);
        line_started_crlf = ct_select_u8(in_scope, scoped_line_started, line_started_crlf);

        // Update cur_line_wf
        let hit_wf = ct_and1(
            ct_and1(line_started_crlf, ct_not1(name_had_ws)),
            ct_eq_u8(next_xov_count, 1u8),
        );
        let non_lf_cur_wf = ct_select_u8(xov_hdr_hit, hit_wf, cur_line_wf);
        let scoped_cur_wf = ct_select_u8(is_lf, 0u8, non_lf_cur_wf);
        cur_line_wf = ct_select_u8(in_scope, scoped_cur_wf, cur_line_wf);

        // Update val_len (bounded <= 65) & val_bad
        let val_char_embedded = ct_and1(ct_and1(in_vtw, non_crlf), ct_not1(is_ws));
        let inc_val_char = ct_or1(val_char_lead, ct_or1(val_char_body, val_char_embedded));
        let sat_val_inc = ct_select_u8(ct_lt_u8(val_len, 65u8), val_len.wrapping_add(1), 65u8);
        let non_lf_val_len = ct_select_u8(
            xov_hdr_hit,
            0u8,
            ct_select_u8(inc_val_char, sat_val_inc, val_len),
        );
        let scoped_val_len = ct_select_u8(is_lf, 0u8, non_lf_val_len);
        val_len = ct_select_u8(in_scope, scoped_val_len, val_len);

        let bare_cr_in_val = in_vcr; // since is_lf == 0 in non_lf path
        let non_lf_val_bad = ct_select_u8(
            xov_hdr_hit,
            0u8,
            ct_or1(val_bad, ct_or1(val_char_embedded, bare_cr_in_val)),
        );
        let scoped_val_bad = ct_select_u8(is_lf, 0u8, non_lf_val_bad);
        val_bad = ct_select_u8(in_scope, scoped_val_bad, val_bad);

        xov_count = next_xov_count;
        prev_cr = ct_select_u8(in_scope, is_cr, prev_cr);

        proof {
            if in_scope == 1u8 {
                assert(i < limit);
                assert(b == hdr[i as int]);
                assert(b_low == spec_ascii_lower(b));
                assert((is_ws == 1u8) <==> spec_is_ows(b));

                // Redaction proof at index i
                assert((do_redact == 1u8) <==> spec_is_xov_value_byte(hdr, i as int)) by {
                    if do_redact == 1u8 {
                        assert(in_xov_val == 1u8 && non_crlf == 1u8);
                        assert(spec_is_xov_header_prefix_at(hdr, cur_line_start, cur_name_start, cur_colon_pos));
                        assert(spec_is_xov_header_prefix(hdr, cur_line_start, cur_colon_pos));
                        assert(cur_colon_pos < i as int);
                    } else if non_crlf == 1u8 {
                        lemma_xov_not_value_byte_step(
                            hdr,
                            i as int,
                            prev_state,
                            cur_line_start,
                            cur_name_start,
                            cur_colon_pos,
                            prev_name_pos,
                        );
                    }
                }

                // Header colon hit proof at index i
                assert((xov_hdr_hit == 1u8) <==> spec_is_xov_header_colon(hdr, i as int)) by {
                    if xov_hdr_hit == 1u8 {
                        assert(spec_is_xov_header_prefix_at(hdr, cur_line_start, cur_name_start, i as int));
                        assert(spec_is_xov_header_prefix(hdr, cur_line_start, i as int));
                    } else if is_colon == 1u8 {
                        lemma_xov_not_header_colon_step(
                            hdr,
                            i as int,
                            prev_state,
                            cur_line_start,
                            cur_name_start,
                            cur_colon_pos,
                            prev_name_pos,
                        );
                    }
                }

                // Update ghost pointers
                if is_lf == 1u8 {
                    if closing_xov_wf == 1u8 {
                        reveal(spec_xov_first_wf_inv);
                        wf_line_start = cur_line_start;
                        wf_line_end = i as int - 1;
                        wf_val_start = cur_val_start;
                        assert(first_xov_well_formed == 1u8);
                        assert(cur_line_wf == 0u8);
                        assert(xov_count >= 1u8);
                        assert(2 <= wf_line_start);
                        assert(prev_val_len == 64u8);
                        assert(cur_val_end == cur_val_start + 64);
                        assert(wf_line_start + 15 == cur_colon_pos);
                        assert(wf_line_start + 15 == seen_colon);
                        assert(wf_line_start + 16 <= wf_val_start);
                        assert(wf_val_start + 64 <= wf_line_end);
                        assert(wf_line_end + 2 <= i as int + 1);
                        assert(wf_line_end + 2 <= limit as int);
                        assert(hdr[wf_line_start - 2] == 0x0du8 && hdr[wf_line_start - 1] == 0x0au8);
                        assert(hdr[wf_line_end] == 0x0du8 && hdr[wf_line_end + 1] == 0x0au8);
                        assert(hdr[wf_line_start + 15] == 0x3au8);
                        assert(forall|kk: int| 0 <= kk < 15 ==> spec_ascii_lower(#[trigger] hdr[wf_line_start + kk]) == spec_xov_name_byte(kk)) by {
                            assert(cur_name_start == wf_line_start);
                        }
                        assert forall|kk: int| wf_line_start <= kk < wf_line_end implies (#[trigger] hdr[kk]) != 0x0au8 && hdr[kk] != 0x0du8 by {
                            if kk < wf_line_start + 15 {
                                let off = kk - wf_line_start;
                                assert(hdr[wf_line_start + off] == hdr[kk]);
                                assert(spec_ascii_lower(hdr[wf_line_start + off]) == spec_xov_name_byte(off));
                                assert(spec_xov_name_byte(off) != 0x0du8);
                            } else if kk == wf_line_start + 15 {
                                assert(hdr[kk] == 0x3au8);
                            } else {
                                assert(cur_colon_pos + 1 <= kk < i as int - 1);
                            }
                        }
                        assert forall|kk: int| wf_line_start + 16 <= kk < wf_val_start implies spec_is_ows(#[trigger] hdr[kk]) by {}
                        assert forall|kk: int| 0 <= kk < 64 implies !spec_is_ows(#[trigger] hdr[wf_val_start + kk]) && tok_buf@[kk] == hdr[wf_val_start + kk] by {
                            assert(do_capture == 0u8);
                            assert(tok_buf@[kk] == prev_tok[kk]);
                        }
                        assert forall|kk: int| wf_val_start + 64 <= kk < wf_line_end implies spec_is_ows(#[trigger] hdr[kk]) by {}
                    }
                    cur_line_start = i as int + 1;
                    assert(state == ST_NAME_START);
                    assert(1 <= cur_line_start <= i as int + 1);
                    assert(hdr[cur_line_start - 1] == 0x0au8);
                    assert((line_started_crlf == 1u8) <==> (cur_line_start >= 2 && hdr[cur_line_start - 2] == 0x0du8));
                } else {
                    if state == ST_OTHER_LINE && (prev_state == ST_NAME_START || prev_state == ST_NAME_MATCH || prev_state == ST_NAME_TRAIL_WS) {
                        lemma_enter_other_line_no_xov_prefix(
                            hdr,
                            i as int,
                            prev_state,
                            cur_line_start,
                            cur_name_start,
                            prev_name_pos,
                        );
                    }
                    if prev_state == ST_NAME_START && ns_match_x == 1u8 {
                        cur_name_start = i as int;
                    }
                    if xov_hdr_hit == 1u8 {
                        cur_colon_pos = i as int;
                        if prev_xov_count == 0u8 {
                            seen_colon = i as int;
                        }
                    }
                    if val_char_lead == 1u8 {
                        cur_val_start = i as int;
                        cur_val_end = i as int + 1;
                    } else if val_char_body == 1u8 {
                        cur_val_end = i as int + 1;
                    } else if prev_state == ST_VAL_BODY && (is_cr == 1u8 || is_ws == 1u8) {
                        cur_val_end = i as int;
                    }
                    if (state == ST_VAL_BODY || state == ST_VAL_TRAIL_WS || state == ST_VAL_CR) && val_bad == 0u8 && cur_line_wf == 1u8 {
                        assert forall|kk: int| 0 <= kk < (if val_len <= 64u8 { val_len as int } else { 64 })
                            implies tok_buf@[kk] == hdr[cur_val_start + kk]
                        by {
                            if val_char_lead == 1u8 {
                                assert(kk == 0);
                                assert(do_capture == 1u8 && prev_val_len == 0u8);
                                assert(tok_buf@[0] == b);
                            } else if val_char_body == 1u8 && prev_val_len < 64u8 {
                                if kk == prev_val_len as int {
                                    assert(do_capture == 1u8);
                                    assert(tok_buf@[kk] == b);
                                } else {
                                    assert(tok_buf@[kk] == prev_tok[kk]);
                                }
                            } else {
                                assert(do_capture == 0u8);
                                assert(tok_buf@[kk] == prev_tok[kk]);
                            }
                        }
                    }
                    if state == ST_VAL_LEAD_WS || state == ST_VAL_BODY || state == ST_VAL_TRAIL_WS || state == ST_VAL_CR {
                        assert(spec_is_xov_header_prefix_at(hdr, cur_line_start, cur_name_start, cur_colon_pos));
                        assert(spec_is_xov_header_prefix(hdr, cur_line_start, cur_colon_pos));
                        assert(cur_colon_pos < i as int + 1);
                        assert(cur_line_start <= cur_name_start && cur_name_start + 15 <= cur_colon_pos);
                        assert((name_had_ws == 0u8) <==> (cur_name_start == cur_line_start && cur_colon_pos == cur_line_start + 15));
                        assert(xov_count >= 1u8);
                        assert(cur_line_wf == if (xov_count == 1u8 && line_started_crlf == 1u8 && name_had_ws == 0u8) { 1u8 } else { 0u8 });
                        assert(cur_line_wf == 1u8 ==> cur_colon_pos == seen_colon);
                        assert(state == ST_VAL_LEAD_WS ==> (val_len == 0u8 && val_bad == 0u8 && (forall|k: int| cur_colon_pos + 1 <= k < i as int + 1 ==> spec_is_ows(#[trigger] hdr[k]) && hdr[k] != 0x0du8 && hdr[k] != 0x0au8)));
                        assert(state == ST_VAL_BODY && val_bad == 0u8 ==> (if i as int + 1 - cur_val_start <= 65 { val_len as int == i as int + 1 - cur_val_start } else { val_len == 65u8 }));
                        assert(state == ST_VAL_TRAIL_WS && val_bad == 0u8 ==> (if cur_val_end - cur_val_start <= 65 { val_len as int == cur_val_end - cur_val_start } else { val_len == 65u8 }));
                        assert(state == ST_VAL_CR && val_bad == 0u8 ==> (forall|k: int| cur_colon_pos + 1 <= k < i as int ==> hdr[k] != 0x0du8 && hdr[k] != 0x0au8));
                        assert(state == ST_VAL_CR && val_bad == 0u8 && val_len > 0u8 ==> (if cur_val_end - cur_val_start <= 65 { val_len as int == cur_val_end - cur_val_start } else { val_len == 65u8 }));
                    }
                }
                if prev_first_wf == 1u8 {
                    reveal(spec_xov_first_wf_inv);
                    assert(prev_cur_line_wf == 0u8);
                    assert(do_capture == 0u8);
                    assert forall|kk: int| 0 <= kk < 64 implies (#[trigger] tok_buf@[kk]) == prev_tok[kk] by {}
                    assert(cur_line_wf == 0u8);
                    assert(first_xov_well_formed == 1u8);
                }
                assert forall|ls: int, le: int|
                    0 <= ls && ls + 15 < le && le + 2 <= limit
                        && #[trigger] spec_is_wf_xov_line_eq(hdr, ls, le, expected_token@)
                        && xov_count == 1u8
                        && ls + 15 < i as int + 1
                    implies spec_xov_wf_progress(
                        hdr,
                        ls,
                        le,
                        expected_token@,
                        i as int + 1,
                        first_xov_well_formed,
                        cur_line_wf,
                        cur_line_start,
                        cur_colon_pos,
                        val_bad,
                        state,
                        val_len,
                        prev_cr,
                    )
                by {
                    reveal(spec_xov_wf_progress);
                    if i as int + 1 < le + 2 {
                        let vs = choose|vs: int| #[trigger] spec_is_wf_xov_val_at(hdr, ls, vs, le, expected_token@);
                        if ls + 15 == i as int {
                            assert(spec_is_xov_header_prefix_at(hdr, ls, ls, ls + 15)) by {
                                assert(forall|kk: int| 0 <= kk < 15 ==> spec_ascii_lower(#[trigger] hdr[ls + kk]) == spec_xov_name_byte(kk));
                                assert(hdr[ls + 15] == 0x3au8);
                            }
                            assert(spec_is_xov_header_prefix(hdr, ls, ls + 15));
                            assert(spec_is_xov_header_colon(hdr, ls + 15));
                            assert(xov_hdr_hit == 1u8);
                            assert(prev_xov_count == 0u8);
                            assert(prev_state != ST_REQ_LINE) by {
                                assert(hdr[ls - 1] == 0x0au8);
                            }
                            lemma_xov_prefix_no_lf(hdr, ls, ls + 15);
                            assert(prev_line_started_crlf == 1u8) by {
                                assert(hdr[ls - 2] == 0x0du8);
                            }
                            assert(cur_name_start == ls) by {
                                if cur_name_start < ls {
                                    assert(spec_is_ows(hdr[cur_name_start]));
                                    assert(hdr[cur_name_start + 0] == hdr[cur_name_start]);
                                    assert(spec_ascii_lower(hdr[cur_name_start + 0]) == spec_xov_name_byte(0));
                                } else if cur_name_start > ls {
                                    assert(spec_is_ows(hdr[ls]));
                                    assert(hdr[ls + 0] == hdr[ls]);
                                    assert(spec_ascii_lower(hdr[ls + 0]) == spec_xov_name_byte(0));
                                }
                            }
                            assert(prev_name_had_ws == 0u8);
                            assert(cur_line_wf == 1u8);
                            assert(val_bad == 0u8);
                            assert(state == ST_VAL_LEAD_WS);
                            assert(val_len == 0u8);
                            assert(cur_line_start == ls);
                            assert(cur_colon_pos == ls + 15);
                        } else {
                            assert(ls + 15 < i as int);
                            assert(prev_xov_count == 1u8) by {
                                assert(xov_count == 1u8);
                                assert(prev_xov_count <= xov_count);
                                if prev_xov_count == 0u8 {
                                    assert(spec_is_xov_header_prefix_at(hdr, ls, ls, ls + 15)) by {
                                        assert(forall|kk: int| 0 <= kk < 15 ==> spec_ascii_lower(#[trigger] hdr[ls + kk]) == spec_xov_name_byte(kk));
                                        assert(hdr[ls + 15] == 0x3au8);
                                    }
                                    assert(spec_is_xov_header_prefix(hdr, ls, ls + 15));
                                    assert(spec_is_xov_header_colon(hdr, ls + 15));
                                    assert(false);
                                }
                            }
                            assert(spec_xov_wf_progress(
                                hdr, ls, le, expected_token@, i as int,
                                prev_first_wf, prev_cur_line_wf, cur_line_start, cur_colon_pos,
                                prev_val_bad, prev_state, prev_val_len, prev_prev_cr,
                            ));
                            assert(xov_hdr_hit == 0u8) by {
                                if xov_hdr_hit == 1u8 {
                                    assert(next_xov_count == 2u8);
                                }
                            }
                            assert(cur_line_start == ls);
                            assert(cur_colon_pos == ls + 15);
                            assert(hdr[i as int] != 0x0au8 || i as int == le + 1);
                            if (i as int) < vs {
                                assert(spec_is_ows(hdr[i as int]));
                                assert(is_lf == 0u8 && is_cr == 0u8 && is_ws == 1u8);
                                assert(state == 4u8 && val_len == 0u8 && val_bad == 0u8 && cur_line_wf == 1u8);
                            } else if (i as int) < vs + 64 {
                                let off = i as int - vs;
                                assert(hdr[vs + off] == hdr[i as int]);
                                assert(!spec_is_ows(hdr[i as int]));
                                assert(hdr[i as int] != 0x0du8 && hdr[i as int] != 0x0au8);
                                assert(is_lf == 0u8 && is_cr == 0u8 && is_ws == 0u8);
                                assert(state == 5u8 && val_len as int == i as int + 1 - vs && val_bad == 0u8 && cur_line_wf == 1u8);
                            } else if (i as int) < le {
                                assert(spec_is_ows(hdr[i as int]));
                                assert(is_lf == 0u8 && is_cr == 0u8 && is_ws == 1u8);
                                assert((state == 5u8 || state == 6u8) && val_len == 64u8 && val_bad == 0u8 && cur_line_wf == 1u8);
                            } else {
                                assert(i as int == le);
                                assert(hdr[le] == 0x0du8);
                                assert(is_lf == 0u8 && is_cr == 1u8);
                                assert(state == 7u8 && val_len == 64u8 && prev_cr == 1u8 && val_bad == 0u8 && cur_line_wf == 1u8);
                            }
                        }
                    } else if i as int == le + 1 {
                        assert(hdr[le + 1] == 0x0au8);
                        assert(closing_xov_wf == 1u8);
                        assert(first_xov_well_formed == 1u8);
                    } else {
                        assert(i as int >= le + 2);
                        assert(prev_xov_count == 1u8) by {
                            assert(xov_count == 1u8);
                            assert(prev_xov_count <= xov_count);
                            if prev_xov_count == 0u8 {
                                assert(spec_is_xov_header_prefix_at(hdr, ls, ls, ls + 15)) by {
                                    assert(forall|kk: int| 0 <= kk < 15 ==> spec_ascii_lower(#[trigger] hdr[ls + kk]) == spec_xov_name_byte(kk));
                                    assert(hdr[ls + 15] == 0x3au8);
                                }
                                assert(spec_is_xov_header_prefix(hdr, ls, ls + 15));
                                assert(spec_is_xov_header_colon(hdr, ls + 15));
                                assert(false);
                            }
                        }
                        assert(spec_xov_wf_progress(
                            hdr, ls, le, expected_token@, i as int,
                            prev_first_wf, prev_cur_line_wf, cur_line_start, cur_colon_pos,
                            prev_val_bad, prev_state, prev_val_len, prev_prev_cr,
                        ));
                        assert(prev_first_wf == 1u8);
                        assert(first_xov_well_formed == 1u8);
                    }
                    assert(spec_xov_wf_progress(
                        hdr, ls, le, expected_token@, i as int + 1,
                        first_xov_well_formed, cur_line_wf, cur_line_start, cur_colon_pos,
                        val_bad, state, val_len, prev_cr,
                    ));
                }
            } else {
                if prev_first_wf == 1u8 {
                    reveal(spec_xov_first_wf_inv);
                    assert(prev_cur_line_wf == 0u8);
                    assert(do_capture == 0u8);
                    assert forall|kk: int| 0 <= kk < 64 implies (#[trigger] tok_buf@[kk]) == prev_tok[kk] by {}
                }
                assert forall|ls: int, le: int|
                    0 <= ls && ls + 15 < le && le + 2 <= limit
                        && #[trigger] spec_is_wf_xov_line_eq(hdr, ls, le, expected_token@)
                        && xov_count == 1u8
                        && ls + 15 < i as int + 1
                    implies spec_xov_wf_progress(
                        hdr, ls, le, expected_token@, i as int + 1,
                        first_xov_well_formed, cur_line_wf, cur_line_start, cur_colon_pos,
                        val_bad, state, val_len, prev_cr,
                    )
                by {
                    reveal(spec_xov_wf_progress);
                    assert(i as int >= limit as int);
                    assert(i as int >= le + 2);
                    assert(spec_xov_wf_progress(
                        hdr, ls, le, expected_token@, i as int,
                        prev_first_wf, prev_cur_line_wf, cur_line_start, cur_colon_pos,
                        prev_val_bad, prev_state, prev_val_len, prev_prev_cr,
                    ));
                    assert(prev_first_wf == 1u8);
                    assert(first_xov_well_formed == 1u8);
                }
            }
        }

        i += 1;
    }

    let struct_ok = ct_and1(
        found_end,
        ct_and1(ct_eq_u8(xov_count, 1u8), first_xov_well_formed),
    );
    let bad_mask = ct_mask_u8(ct_not1(struct_ok));
    let prev_t0 = tok_buf[0];
    tok_buf[0] = (prev_t0 & !bad_mask) | ((expected_token[0] ^ 1u8) & bad_mask);
    let origin_ok = verify_origin_token_64_ct(&tok_buf, expected_token);
    proof {
        if found_end == 0u8 {
            assert(struct_ok == 0u8);
            assert(bad_mask == 0xffu8);
            let t0 = tok_buf@[0];
            let e0 = expected_token@[0];
            assert(t0 == (e0 ^ 1u8)) by (bit_vector)
                requires
                    bad_mask == 0xffu8,
                    t0 == ((prev_t0 & !bad_mask) | ((e0 ^ 1u8) & bad_mask));
            assert(t0 != e0) by (bit_vector)
                requires t0 == (e0 ^ 1u8);
            assert(!origin_ok);
        } else {
            assert(limit >= 4);
            if struct_ok == 0u8 {
                assert(bad_mask == 0xffu8);
                let t0 = tok_buf@[0];
                let e0 = expected_token@[0];
                assert(t0 == (e0 ^ 1u8)) by (bit_vector)
                    requires
                        bad_mask == 0xffu8,
                        t0 == ((prev_t0 & !bad_mask) | ((e0 ^ 1u8) & bad_mask));
                assert(t0 != e0) by (bit_vector)
                    requires t0 == (e0 ^ 1u8);
                assert(!origin_ok);
            } else {
                assert(bad_mask == 0u8);
                let t0 = tok_buf@[0];
                let e0 = expected_token@[0];
                assert(t0 == prev_t0) by (bit_vector)
                    requires
                        bad_mask == 0u8,
                        t0 == ((prev_t0 & !bad_mask) | ((e0 ^ 1u8) & bad_mask));
            }
        }
        assert(orig_prefix.subrange(0, spec_xov_limit(orig_prefix)) =~= hdr);
        assert(origin_ok <==> spec_xov_authenticated(orig_prefix, expected_token@)) by {
            reveal(spec_xov_first_wf_inv);
            if origin_ok {
                assert(found_end == 1u8 && struct_ok == 1u8);
                assert(xov_count == 1u8 && first_xov_well_formed == 1u8);
                assert(tok_buf@ =~= expected_token@);
                assert(spec_is_wf_xov_line_eq(hdr, wf_line_start, wf_line_end, expected_token@)) by {
                    assert(wf_line_start + 16 <= wf_val_start);
                    assert(wf_val_start + 64 <= wf_line_end);
                    assert(expected_token@.len() == 64);
                    assert forall|kk: int| wf_line_start + 16 <= kk < wf_val_start implies spec_is_ows(#[trigger] hdr[kk]) by {}
                    assert forall|kk: int| 0 <= kk < 64 implies !spec_is_ows(#[trigger] hdr[wf_val_start + kk]) && hdr[wf_val_start + kk] == expected_token@[kk] by {
                        assert(tok_buf@[kk] == expected_token@[kk]);
                    }
                    assert forall|kk: int| wf_val_start + 64 <= kk < wf_line_end implies spec_is_ows(#[trigger] hdr[kk]) by {}
                    assert(spec_is_wf_xov_val_at(hdr, wf_line_start, wf_val_start, wf_line_end, expected_token@));
                }
                assert forall|cp: int| #[trigger] spec_is_xov_header_colon(hdr, cp) implies cp == wf_line_start + 15 by {
                    assert(0 <= cp < limit as int);
                    assert(cp == seen_colon);
                }
                assert(spec_xov_authenticated_at(hdr, wf_line_start, wf_line_end, expected_token@));
                assert(spec_xov_authenticated_ls(hdr, wf_line_start, expected_token@));
                assert(spec_xov_authenticated(orig_prefix, expected_token@));
            } else if spec_xov_authenticated(orig_prefix, expected_token@) {
                reveal(spec_xov_wf_progress);
                assert(spec_has_crlfcrlf(orig_prefix));
                assert(found_end == 1u8);
                let ls = choose|ls: int| #[trigger] spec_xov_authenticated_ls(hdr, ls, expected_token@);
                let le = choose|le: int| #[trigger] spec_xov_authenticated_at(hdr, ls, le, expected_token@);
                assert(spec_xov_authenticated_at(hdr, ls, le, expected_token@));
                assert(spec_is_wf_xov_line_eq(hdr, ls, le, expected_token@));
                assert(spec_is_xov_header_colon(hdr, ls + 15)) by {
                    assert(ls + 15 < le && le + 2 <= hdr.len());
                    assert(forall|kk: int| 0 <= kk < 15 ==> spec_ascii_lower(#[trigger] hdr[ls + kk]) == spec_xov_name_byte(kk));
                    assert(hdr[ls + 15] == 0x3au8);
                    assert(spec_is_xov_header_prefix_at(hdr, ls, ls, ls + 15));
                    assert(spec_is_xov_header_prefix(hdr, ls, ls + 15));
                }
                assert(xov_count == 1u8) by {
                    assert(xov_count != 0u8);
                    if xov_count == 2u8 {
                        let cp2 = choose|cp2: int| 0 <= cp2 < len && cp2 < limit && #[trigger] spec_is_xov_header_colon(hdr, cp2) && cp2 != seen_colon;
                        assert(cp2 == ls + 15 && seen_colon == ls + 15);
                    }
                }
                assert(first_xov_well_formed == 1u8);
                assert(struct_ok == 1u8);
                assert(wf_line_start == ls) by {
                    assert(wf_line_start + 15 == seen_colon);
                    assert(seen_colon == ls + 15);
                }
                assert(wf_line_end == le) by {
                    if wf_line_end < le {
                        assert(wf_line_start <= wf_line_end + 1 < le);
                        assert(hdr[wf_line_end + 1] == 0x0au8);
                        assert(false);
                    } else if le < wf_line_end {
                        assert(wf_line_start <= le + 1 < wf_line_end);
                        assert(hdr[le + 1] == 0x0au8);
                        assert(false);
                    }
                }
                let vs = choose|vs: int| #[trigger] spec_is_wf_xov_val_at(hdr, ls, vs, le, expected_token@);
                assert(wf_val_start == vs) by {
                    if wf_val_start < vs {
                        assert(spec_is_ows(hdr[wf_val_start]));
                    } else if vs < wf_val_start {
                        assert(spec_is_ows(hdr[vs]));
                    }
                }
                assert forall|kk: int| 0 <= kk < 64 implies tok_buf@[kk] == expected_token@[kk] by {
                    assert(hdr[vs + kk] == hdr[wf_val_start + kk]);
                }
                assert(tok_buf@ =~= expected_token@);
                assert(origin_ok);
            }
        }
    }

    let mut z: usize = 0;
    while z < 64
        invariant
            0 <= z <= 64,
        decreases 64 - z,
    {
        // CT: prevent compiler eliding secret zeroization.
        tok_buf[z] = ct_barrier_u8(0u8);
        z += 1;
    }

    (limit, origin_ok)
}

} // verus!
