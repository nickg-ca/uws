//! Strict constant-time RFC 4648 Base64 decoder.

use vstd::prelude::*;

use crate::ct::{
    ct_and1, ct_eq_u8, ct_eq_usize, ct_in_range_u8, ct_lt_usize, ct_not1, ct_or1, ct_select_u8,
    ct_select_usize,
};

verus! {

// ===========================================================================
// 1. RFC 4648 Base64 & Base64url Codecs
// ===========================================================================

pub open spec fn spec_b64url_char(idx: u8) -> u8 {
    let x = idx & 0x3fu8;
    if x < 26 {
        (0x41 + x) as u8
    } else if x < 52 {
        (0x61 + (x - 26)) as u8
    } else if x < 62 {
        (0x30 + (x - 52)) as u8
    } else if x == 62 {
        0x2du8
    } else {
        0x5fu8
    }
}

pub open spec fn spec_b64std_char(idx: u8) -> u8 {
    let x = idx & 0x3fu8;
    if x < 26 {
        (0x41 + x) as u8
    } else if x < 52 {
        (0x61 + (x - 26)) as u8
    } else if x < 62 {
        (0x30 + (x - 52)) as u8
    } else if x == 62 {
        0x2bu8
    } else {
        0x2fu8
    }
}

pub open spec fn spec_b64std_val(ch: u8) -> Option<u8> {
    if ch >= 0x41u8 && ch <= 0x5au8 {
        Some((ch - 0x41u8) as u8)
    } else if ch >= 0x61u8 && ch <= 0x7au8 {
        Some((26 + (ch - 0x61u8)) as u8)
    } else if ch >= 0x30u8 && ch <= 0x39u8 {
        Some((52 + (ch - 0x30u8)) as u8)
    } else if ch == 0x2bu8 {
        Some(62u8)
    } else if ch == 0x2fu8 {
        Some(63u8)
    } else {
        None
    }
}

pub fn b64std_decode_byte_ct(ch: u8) -> (r: (u8, u8, u8))
    ensures
        r.1 <= 1u8,
        r.2 <= 1u8,
        (r.1 == 1u8) <==> spec_b64std_val(ch).is_some(),
        r.1 == 1u8 ==> (r.0 < 64u8 && Some(r.0) == spec_b64std_val(ch)),
        (r.2 == 1u8) <==> (ch == 0x3du8),
{
    let is_up = ct_in_range_u8(ch, 0x41u8, 0x5au8);
    let is_lo = ct_in_range_u8(ch, 0x61u8, 0x7au8);
    let is_di = ct_in_range_u8(ch, 0x30u8, 0x39u8);
    let is_pl = ct_eq_u8(ch, 0x2bu8);
    let is_sl = ct_eq_u8(ch, 0x2fu8);
    let is_eq = ct_eq_u8(ch, 0x3du8);

    #[cfg_attr(verus_only, verifier::truncate)]
    let v_up = (((ch as u16 + 256u16 - 0x41u16) as u16) & 0xffu16) as u8;
    #[cfg_attr(verus_only, verifier::truncate)]
    let v_lo = (((ch as u16 + 256u16 - 71u16) as u16) & 0xffu16) as u8;
    #[cfg_attr(verus_only, verifier::truncate)]
    let v_di = (((ch as u16 + 4u16) as u16) & 0xffu16) as u8;

    assert(
        (is_up == 1u8 ==> v_up == ((ch - 0x41u8) as u8) && v_up < 26u8)
        && (is_lo == 1u8 ==> v_lo == ((26u8 + (ch - 0x61u8)) as u8) && v_lo < 52u8)
        && (is_di == 1u8 ==> v_di == ((52u8 + (ch - 0x30u8)) as u8) && v_di < 62u8)
    ) by (bit_vector)
        requires
            is_up == if ch >= 0x41u8 && ch <= 0x5au8 { 1u8 } else { 0u8 },
            is_lo == if ch >= 0x61u8 && ch <= 0x7au8 { 1u8 } else { 0u8 },
            is_di == if ch >= 0x30u8 && ch <= 0x39u8 { 1u8 } else { 0u8 },
            v_up == ((((ch as u16 + 256u16 - 0x41u16) as u16) & 0xffu16) as u8),
            v_lo == ((((ch as u16 + 256u16 - 71u16) as u16) & 0xffu16) as u8),
            v_di == ((((ch as u16 + 4u16) as u16) & 0xffu16) as u8),
    ;

    let mut is_alpha = ct_select_u8(0u8, 1u8, is_sl);
    is_alpha = ct_select_u8(is_alpha, 1u8, is_pl);
    is_alpha = ct_select_u8(is_alpha, 1u8, is_di);
    is_alpha = ct_select_u8(is_alpha, 1u8, is_lo);
    is_alpha = ct_select_u8(is_alpha, 1u8, is_up);

    let mut val = ct_select_u8(0u8, 63u8, is_sl);
    val = ct_select_u8(val, 62u8, is_pl);
    val = ct_select_u8(val, v_di, is_di);
    val = ct_select_u8(val, v_lo, is_lo);
    val = ct_select_u8(val, v_up, is_up);

    (val, is_alpha, is_eq)
}

pub open spec fn spec_base64_quartet_valid(s: Seq<u8>, g: int, total_groups: int) -> bool
    recommends
        0 <= g < total_groups,
        s.len() == total_groups * 4,
{
    let i = g * 4;
    let b0 = s[i];
    let b1 = s[i + 1];
    let b2 = s[i + 2];
    let b3 = s[i + 3];
    let v0 = spec_b64std_val(b0);
    let v1 = spec_b64std_val(b1);
    let v2 = spec_b64std_val(b2);
    let v3 = spec_b64std_val(b3);
    if g + 1 < total_groups {
        v0.is_some() && v1.is_some() && v2.is_some() && v3.is_some()
    } else {
        v0.is_some() && v1.is_some() && (
            (v2.is_some() && v3.is_some())
            || (v2.is_some() && b3 == 0x3du8 && ((v2.unwrap() & 0x03u8) == 0u8))
            || (b2 == 0x3du8 && b3 == 0x3du8 && ((v1.unwrap() & 0x0fu8) == 0u8))
        )
    }
}

pub open spec fn spec_base64_decode_strict_valid(s: Seq<u8>) -> bool {
    &&& s.len() % 4 == 0
    &&& forall|g: int| 0 <= g < (s.len() / 4) ==> #[trigger] spec_base64_quartet_valid(s, g, (s.len() / 4) as int)
}

pub open spec fn spec_base64_decode_strict_len(s: Seq<u8>) -> int {
    if s.len() == 0 {
        0
    } else {
        let groups = s.len() / 4;
        let last = (groups - 1) * 4;
        if s[last + 2] == 0x3du8 && s[last + 3] == 0x3du8 {
            groups * 3 - 2
        } else if s[last + 3] == 0x3du8 {
            groups * 3 - 1
        } else {
            (groups * 3) as int
        }
    }
}

pub open spec fn spec_base64_decode_strict_byte(s: Seq<u8>, out_idx: int) -> u8 {
    let g = out_idx / 3;
    let k = out_idx % 3;
    let i = g * 4;
    let v0 = spec_b64std_val(s[i]).unwrap();
    let v1 = spec_b64std_val(s[i + 1]).unwrap();
    if k == 0 {
        ((v0 << 2) | (v1 >> 4)) as u8
    } else if k == 1 {
        let v2 = spec_b64std_val(s[i + 2]).unwrap();
        (((v1 & 0x0fu8) << 4) | (v2 >> 2)) as u8
    } else {
        let v2 = spec_b64std_val(s[i + 2]).unwrap();
        let v3 = spec_b64std_val(s[i + 3]).unwrap();
        (((v2 & 0x03u8) << 6) | v3) as u8
    }
}

pub open spec fn spec_base64_decode_strict(s: Seq<u8>) -> Option<Seq<u8>> {
    if spec_base64_decode_strict_valid(s) {
        let n = spec_base64_decode_strict_len(s);
        Some(Seq::new(n as nat, |j: int| spec_base64_decode_strict_byte(s, j)))
    } else {
        None
    }
}

/// Strictly decode RFC 4648 padded `base64` over secret length `secret_len <= src.len()` in constant time
/// (zero secret-dependent branches or memory accesses; rejects whitespace, base64url chars, non-trailing `=`,
/// and non-canonical non-zero pad bits).
/// Returns `(ok, decoded_len)` where `decoded_len == 0` when `!ok`.
#[inline(never)]
pub fn base64_decode_strict_ct(
    src: &[u8],
    secret_len: usize,
    out: &mut [u8],
) -> (res: (bool, usize))
    requires
        src@.len() <= 12288,
        src@.len() % 4 == 0,
        secret_len <= src@.len(),
        old(out)@.len() >= (src@.len() / 4) * 3,
    ensures
        final(out)@.len() == old(out)@.len(),
        res.0 <==> spec_base64_decode_strict(src@.subrange(0, secret_len as int)).is_some(),
        res.0 ==> {
            let expected = spec_base64_decode_strict(src@.subrange(0, secret_len as int)).unwrap();
            &&& res.1 == expected.len()
            &&& res.1 <= (src@.len() / 4) * 3
            &&& final(out)@.subrange(0, res.1 as int) =~= expected
        },
        !res.0 ==> res.1 == 0,
{
    let groups = src.len() / 4;
    let rem_len = secret_len & 3usize;
    let _s64: u64 = secret_len as u64;
    let _rem64: u64 = rem_len as u64;
    assert(_rem64 <= 3u64 && ((_rem64 == 0u64) <==> (_s64 % 4u64 == 0u64))) by (bit_vector)
        requires
            _s64 <= 12288u64,
            _rem64 == (_s64 & 3u64),
    ;
    let mod4_ok = ct_eq_usize(rem_len, 0);
    let mut valid: u8 = mod4_ok;
    let mut acc_len: usize = 0;

    let ghost active = src@.subrange(0, secret_len as int);
    assert(mod4_ok == 1u8 <==> (secret_len % 4usize == 0usize));

    let mut g: usize = 0;
    while g < groups
        invariant
            0 <= g <= groups,
            groups == src@.len() / 4,
            src@.len() <= 12288,
            src@.len() % 4 == 0,
            secret_len <= src@.len(),
            out@.len() == old(out)@.len(),
            out@.len() >= groups * 3,
            valid <= 1u8,
            active =~= src@.subrange(0, secret_len as int),
            mod4_ok == if secret_len % 4 == 0 { 1u8 } else { 0u8 },
            valid == 1u8 ==> secret_len % 4 == 0,
            (valid == 1u8) <==> (secret_len % 4 == 0 && forall|gg: int|
                0 <= gg < g && gg < secret_len / 4
                    ==> #[trigger] spec_base64_quartet_valid(active, gg, (secret_len / 4) as int)),
            acc_len <= g * 3,
            valid == 1u8 ==> {
                if g * 4 <= secret_len {
                    if secret_len == 0 || g * 4 < secret_len {
                        acc_len == g * 3
                    } else {
                        acc_len == spec_base64_decode_strict_len(active)
                    }
                } else {
                    acc_len == spec_base64_decode_strict_len(active)
                }
            },
            valid == 1u8 ==> forall|j: int|
                0 <= j < acc_len ==> (#[trigger] out@[j]) == spec_base64_decode_strict_byte(active, j),
        decreases groups - g,
    {
        let idx = g * 4;
        let active_g = ct_lt_usize(idx, secret_len);
        let is_last_g = ct_eq_usize(idx + 4, secret_len);

        let b0 = src[idx];
        let b1 = src[idx + 1];
        let b2 = src[idx + 2];
        let b3 = src[idx + 3];

        let (v0, a0, _) = b64std_decode_byte_ct(b0);
        let (v1, a1, _) = b64std_decode_byte_ct(b1);
        let (v2, a2, eq2) = b64std_decode_byte_ct(b2);
        let (v3, a3, eq3) = b64std_decode_byte_ct(b3);

        let a01 = ct_and1(a0, a1);
        let full_ok = ct_and1(a01, ct_and1(a2, a3));
        let pad1_z = ct_eq_u8(v2 & 0x03u8, 0u8);
        let pad2_z = ct_eq_u8(v1 & 0x0fu8, 0u8);
        let pad1_ok = ct_and1(ct_and1(a01, a2), ct_and1(eq3, pad1_z));
        let pad2_ok = ct_and1(ct_and1(a01, eq2), ct_and1(eq3, pad2_z));
        let last_ok = ct_or1(full_ok, ct_or1(pad1_ok, pad2_ok));
        let q_ok = ct_select_u8(full_ok, last_ok, is_last_g);

        let step_ok = ct_select_u8(1u8, q_ok, active_g);
        valid = ct_and1(valid, step_ok);

        let d0 = ((v0 << 2) | (v1 >> 4)) as u8;
        let d1 = (((v1 & 0x0fu8) << 4) | (v2 >> 2)) as u8;
        let d2 = (((v2 & 0x03u8) << 6) | v3) as u8;

        let last_eq2 = ct_and1(is_last_g, eq2);
        let last_eq23 = ct_and1(is_last_g, ct_or1(eq2, eq3));
        let write0 = active_g;
        let write1 = ct_and1(active_g, ct_not1(last_eq2));
        let write2 = ct_and1(active_g, ct_not1(last_eq23));

        out[g * 3] = ct_select_u8(0u8, d0, write0);
        out[g * 3 + 1] = ct_select_u8(0u8, d1, write1);
        out[g * 3 + 2] = ct_select_u8(0u8, d2, write2);

        let _is_last_g_b = is_last_g == 1u8;
        let q_bytes: usize = 1 + (ct_not1(last_eq2) as usize) + (ct_not1(last_eq23) as usize);
        let inc = ct_select_usize(0, q_bytes, active_g);
        acc_len = acc_len + inc;

        proof {
            if mod4_ok == 1u8 && g < groups {
                let total_groups: int = (secret_len / 4) as int;
                assert(secret_len == total_groups * 4);
                assert((active_g == 1u8) <==> ((g as int) < total_groups)) by (nonlinear_arith)
                    requires
                        idx == g * 4,
                        secret_len == total_groups * 4,
                        active_g == if idx < secret_len { 1u8 } else { 0u8 };
                assert((is_last_g == 1u8) <==> ((g as int) + 1 == total_groups)) by (nonlinear_arith)
                    requires
                        idx == g * 4,
                        secret_len == total_groups * 4,
                        is_last_g == if idx + 4 == secret_len { 1u8 } else { 0u8 };
                if active_g == 1u8 {
                    let gi = g as int;
                    assert(active[gi * 4] == b0);
                    assert(active[gi * 4 + 1] == b1);
                    assert(active[gi * 4 + 2] == b2);
                    assert(active[gi * 4 + 3] == b3);
                    if a2 == 1u8 {
                        assert((v2 & 0x03u8 == 0u8) <==> (pad1_z == 1u8));
                    }
                    if a1 == 1u8 {
                        assert((v1 & 0x0fu8 == 0u8) <==> (pad2_z == 1u8));
                    }
                    assert((q_ok == 1u8) <==> spec_base64_quartet_valid(active, gi, total_groups));
                    if valid == 1u8 {
                        let base_out = (g as int) * 3;
                        if is_last_g == 0u8 {
                            assert(write0 == 1u8 && write1 == 1u8 && write2 == 1u8);
                            assert(q_bytes == 3);
                            assert(out@[base_out] == spec_base64_decode_strict_byte(active, base_out));
                            assert(out@[base_out + 1] == spec_base64_decode_strict_byte(active, base_out + 1));
                            assert(out@[base_out + 2] == spec_base64_decode_strict_byte(active, base_out + 2));
                        } else {
                            assert(gi + 1 == total_groups);
                            assert(out@[base_out] == spec_base64_decode_strict_byte(active, base_out));
                            if eq2 == 0u8 {
                                assert(write1 == 1u8);
                                assert(out@[base_out + 1] == spec_base64_decode_strict_byte(active, base_out + 1));
                            }
                            if eq2 == 0u8 && eq3 == 0u8 {
                                assert(write2 == 1u8);
                                assert(out@[base_out + 2] == spec_base64_decode_strict_byte(active, base_out + 2));
                            }
                        }
                    }
                }
            }
            let _ = _is_last_g_b;
        }

        g += 1;
    }

    let final_len = ct_select_usize(0, acc_len, valid);
    ((valid != 0), final_len)
}

} // verus!
