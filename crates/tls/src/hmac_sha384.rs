//! Verus-verified HMAC-SHA384 (RFC 2104 / FIPS 198-1), built on the verified
//! `SHA-384` implementation in [`crate::sha384`].

use vstd::prelude::*;

use crate::aead::{ct_barrier_u64, write_u64_be, zeroize_slice};
use crate::sha384::{sha384, sha384_compress_block};

verus! {

// ---------------------------------------------------------------------------
// Specifications
// ---------------------------------------------------------------------------

/// 128-byte HMAC-SHA384 key block (`H(key)` if `key.len() > 128`, else `key`, zero-padded to 128).
pub open spec fn spec_hmac_sha384_key_block(key: Seq<u8>) -> Seq<u8> {
    let raw = if key.len() > 128 { crate::sha384::spec_sha384(key) } else { key };
    raw + Seq::new((128 - raw.len()) as nat, |_i: int| 0u8)
}

/// Byte-wise XOR of a 128-byte HMAC key block with `pad_byte` (`0x36` or `0x5c`).
pub open spec fn spec_hmac_sha384_xor_pad(k_block: Seq<u8>, pad_byte: u8) -> Seq<u8> {
    Seq::new(128, |i: int| (k_block[i] ^ pad_byte))
}

/// RFC 2104 / FIPS 198-1 HMAC-SHA384 specification (48-byte tag).
pub open spec fn spec_hmac_sha384(key: Seq<u8>, msg: Seq<u8>) -> Seq<u8> {
    let kb = spec_hmac_sha384_key_block(key);
    let ipad = spec_hmac_sha384_xor_pad(kb, 0x36u8);
    let opad = spec_hmac_sha384_xor_pad(kb, 0x5cu8);
    crate::sha384::spec_sha384(opad + crate::sha384::spec_sha384(ipad + msg))
}

pub proof fn lemma_spec_hmac_sha384_len(key: Seq<u8>, msg: Seq<u8>)
    ensures
        spec_hmac_sha384(key, msg).len() == 48,
{
    let kb = spec_hmac_sha384_key_block(key);
    let ipad = spec_hmac_sha384_xor_pad(kb, 0x36u8);
    let opad = spec_hmac_sha384_xor_pad(kb, 0x5cu8);
    crate::sha384::lemma_spec_sha384_len(opad + crate::sha384::spec_sha384(ipad + msg));
}

// ---------------------------------------------------------------------------
// Internal SHA-384 helpers (128-byte prefix block + arbitrary tail)
// ---------------------------------------------------------------------------

proof fn lemma_sha384_blocks_len_local(st: Seq<u64>, padded: Seq<u8>)
    requires
        st.len() == 8,
    ensures
        crate::sha384::spec_sha384_blocks(st, padded).len() == 8,
    decreases padded.len(),
{
    reveal(crate::sha384::spec_sha384_blocks);
    reveal(crate::sha384::spec_sha384_compress);
    if padded.len() >= 128 {
        lemma_sha384_blocks_len_local(
            crate::sha384::spec_sha384_compress(st, padded.subrange(0, 128)),
            padded.subrange(128, padded.len() as int),
        );
    }
}

proof fn lemma_sha384_compress_congr_local(st: Seq<u64>, b1: Seq<u8>, b2: Seq<u8>)
    requires
        b1.len() >= 128 && b2.len() >= 128,
        b1.subrange(0, 128) == b2.subrange(0, 128),
    ensures
        crate::sha384::spec_sha384_compress(st, b1) == crate::sha384::spec_sha384_compress(st, b2),
{
    reveal(crate::sha384::spec_sha384_compress);
}

proof fn lemma_bitlen_u128(n: usize)
    requires
        n <= 0x1fff_ffff_ffff_ff7f_u64,
    ensures
        ({
            let total_bytes: u128 = add(n as u128, 128u128);
            let bit_len: u128 = total_bytes << 3u128;
            let hi_w: u128 = bit_len >> 64u128;
            let lo_w: u128 = bit_len & 0xffff_ffff_ffff_ffffu128;
            let hi: u64 = hi_w as u64;
            let lo: u64 = lo_w as u64;
            let full: nat = ((((n as nat) + 128) * 8)
                % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat);
            hi_w <= 0xffff_ffff_ffff_ffffu128
                && lo_w <= 0xffff_ffff_ffff_ffffu128
                && hi == (full / 0x1_0000_0000_0000_0000nat) as u64
                && lo == (full % 0x1_0000_0000_0000_0000nat) as u64
        }),
{
    let x: u128 = add(n as u128, 128u128);
    let bl: u128 = x << 3u128;
    assert((bl >> 64u128) <= 0xffff_ffff_ffff_ffffu128
        && (bl & 0xffff_ffff_ffff_ffffu128) <= 0xffff_ffff_ffff_ffffu128
        && (bl >> 64u128) as u64 == ((bl as nat) / 0x1_0000_0000_0000_0000nat) as u64
        && (bl & 0xffff_ffff_ffff_ffffu128) as u64
            == ((bl as nat) % 0x1_0000_0000_0000_0000nat) as u64) by (bit_vector)
        requires
            x <= 0x1fff_ffff_ffff_ffff_u128,
            bl == (x << 3u128),
    ;
    assert((bl as nat) == (x as nat) * 8) by (bit_vector)
        requires
            x <= 0x1fff_ffff_ffff_ffff_u128,
            bl == (x << 3u128),
    ;
}

proof fn lemma_pad_short_local(
    data: Seq<u8>,
    off: nat,
    rem: usize,
    pad: Seq<u8>,
    hi: u64,
    lo: u64,
    st_before: Seq<u64>,
    st_after: Seq<u64>,
)
    requires
        off + rem == data.len(),
        off % 128 == 0,
        rem < 112,
        pad.len() == 256,
        forall|k: int| 0 <= k < (rem as int) ==> pad[k] == data[(off as int) + k],
        pad[rem as int] == 0x80u8,
        forall|k: int| (rem as int) + 1 <= k < 112 ==> pad[k] == 0u8,
        pad.subrange(112, 120) == crate::sha384::spec_u64_be_bytes(hi),
        pad.subrange(120, 128) == crate::sha384::spec_u64_be_bytes(lo),
        hi == ((((data.len() as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat)
            / 0x1_0000_0000_0000_0000nat) as u64,
        lo == ((((data.len() as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat)
            % 0x1_0000_0000_0000_0000nat) as u64,
        st_before == crate::sha384::spec_sha384_blocks(
            crate::sha384::spec_sha384_iv(),
            data.subrange(0, off as int),
        ),
        st_after == crate::sha384::spec_sha384_compress(st_before, pad.subrange(0, 128)),
    ensures
        st_after == crate::sha384::spec_sha384_blocks(
            crate::sha384::spec_sha384_iv(),
            crate::sha384::spec_sha384_pad(data),
        ),
{
    reveal(crate::sha384::spec_sha384_pad);
    assert((data.len() as int) % 128 == rem as int);
    let b1 = data.subrange(off as int, data.len() as int)
        + seq![0x80u8]
        + Seq::new((111 - (rem as int)) as nat, |_k: int| 0u8)
        + crate::sha384::spec_u64_be_bytes(hi)
        + crate::sha384::spec_u64_be_bytes(lo);
    assert forall|k: int| 0 <= k < 128 implies #[trigger] pad.subrange(0, 128)[k] == b1[k] by {
        if k < rem as int {
            assert(b1[k] == data[(off as int) + k]);
        } else if k == rem as int {
            assert(b1[k] == 0x80u8);
        } else if k < 112 {
            assert(b1[k] == 0u8);
        } else if k < 120 {
            assert(pad.subrange(0, 128)[k] == pad.subrange(112, 120)[k - 112]);
            assert(b1[k] == crate::sha384::spec_u64_be_bytes(hi)[k - 112]);
        } else {
            assert(pad.subrange(0, 128)[k] == pad.subrange(120, 128)[k - 120]);
            assert(b1[k] == crate::sha384::spec_u64_be_bytes(lo)[k - 120]);
        }
    }
    assert(pad.subrange(0, 128) =~= b1);
    lemma_sha384_compress_congr_local(st_before, pad.subrange(0, 128), b1);
    let full_prefix = data.subrange(0, off as int);
    assert(full_prefix + b1 =~= crate::sha384::spec_sha384_pad(data));
    crate::sha384::lemma_sha384_blocks_step(crate::sha384::spec_sha384_iv(), full_prefix, b1);
}

proof fn lemma_pad_long_local(
    data: Seq<u8>,
    off: nat,
    rem: usize,
    pad: Seq<u8>,
    hi: u64,
    lo: u64,
    st_before: Seq<u64>,
    st_mid: Seq<u64>,
    st_after: Seq<u64>,
)
    requires
        off + rem == data.len(),
        off % 128 == 0,
        112 <= rem < 128,
        pad.len() == 256,
        forall|k: int| 0 <= k < (rem as int) ==> pad[k] == data[(off as int) + k],
        pad[rem as int] == 0x80u8,
        forall|k: int| (rem as int) + 1 <= k < 240 ==> pad[k] == 0u8,
        pad.subrange(240, 248) == crate::sha384::spec_u64_be_bytes(hi),
        pad.subrange(248, 256) == crate::sha384::spec_u64_be_bytes(lo),
        hi == ((((data.len() as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat)
            / 0x1_0000_0000_0000_0000nat) as u64,
        lo == ((((data.len() as nat) * 8) % 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat)
            % 0x1_0000_0000_0000_0000nat) as u64,
        st_before == crate::sha384::spec_sha384_blocks(
            crate::sha384::spec_sha384_iv(),
            data.subrange(0, off as int),
        ),
        st_mid == crate::sha384::spec_sha384_compress(st_before, pad.subrange(0, 128)),
        st_after == crate::sha384::spec_sha384_compress(st_mid, pad.subrange(128, 256)),
    ensures
        st_after == crate::sha384::spec_sha384_blocks(
            crate::sha384::spec_sha384_iv(),
            crate::sha384::spec_sha384_pad(data),
        ),
{
    reveal(crate::sha384::spec_sha384_pad);
    assert((data.len() as int) % 128 == rem as int);
    let b1 = data.subrange(off as int, data.len() as int)
        + seq![0x80u8]
        + Seq::new((127 - (rem as int)) as nat, |_k: int| 0u8);
    let b2 = Seq::new(112, |_k: int| 0u8)
        + crate::sha384::spec_u64_be_bytes(hi)
        + crate::sha384::spec_u64_be_bytes(lo);
    assert forall|k: int| 0 <= k < 128 implies #[trigger] pad.subrange(0, 128)[k] == b1[k] by {
        if k < rem as int {
            assert(b1[k] == data[(off as int) + k]);
        } else if k == rem as int {
            assert(b1[k] == 0x80u8);
        } else {
            assert(b1[k] == 0u8);
        }
    }
    assert forall|k: int| 0 <= k < 128 implies #[trigger] pad.subrange(128, 256)[k] == b2[k] by {
        if k < 112 {
            assert(b2[k] == 0u8);
        } else if k < 120 {
            assert(pad.subrange(128, 256)[k] == pad.subrange(240, 248)[k - 112]);
            assert(b2[k] == crate::sha384::spec_u64_be_bytes(hi)[k - 112]);
        } else {
            assert(pad.subrange(128, 256)[k] == pad.subrange(248, 256)[k - 120]);
            assert(b2[k] == crate::sha384::spec_u64_be_bytes(lo)[k - 120]);
        }
    }
    assert(pad.subrange(0, 128) =~= b1);
    assert(pad.subrange(128, 256) =~= b2);
    lemma_sha384_compress_congr_local(st_before, pad.subrange(0, 128), b1);
    lemma_sha384_compress_congr_local(st_mid, pad.subrange(128, 256), b2);
    let full_prefix = data.subrange(0, off as int);
    crate::sha384::lemma_sha384_blocks_step(crate::sha384::spec_sha384_iv(), full_prefix, b1);
    crate::sha384::lemma_sha384_blocks_step(crate::sha384::spec_sha384_iv(), full_prefix + b1, b2);
    assert((full_prefix + b1) + b2 =~= crate::sha384::spec_sha384_pad(data));
}

proof fn lemma_join_6x8_bytes_local(out: Seq<u8>, st: Seq<u64>)
    requires
        out.len() == 48,
        st.len() == 8,
        forall|w: int|
            0 <= w < 6
                ==> #[trigger] out.subrange(w * 8, w * 8 + 8) == crate::sha384::spec_u64_be_bytes(
                    st[w],
                ),
    ensures
        out == crate::sha384::spec_sha384_words_to_bytes(st),
{
    assert forall|i: int|
        0 <= i < 48 implies #[trigger] out[i] == crate::sha384::spec_sha384_words_to_bytes(st)[i] by {
        let w = i / 8;
        let sub = out.subrange(w * 8, w * 8 + 8);
        assert(sub == crate::sha384::spec_u64_be_bytes(st[w]));
        assert(out[i] == sub[i - w * 8]);
    }
    assert(out =~= crate::sha384::spec_sha384_words_to_bytes(st));
}

/// Compute `SHA-384(block128 || tail)` without concatenating `block128` and `tail`.
fn sha384_prefix_block(block128: &[u8; 128], tail: &[u8]) -> (out: [u8; 48])
    requires
        tail@.len() <= 0x1fff_ffff_ffff_ff7f_u64,
    ensures
        out@.len() == 48,
        out@ == crate::sha384::spec_sha384(block128@ + tail@),
{
    let mut state: [u64; 8] = [
        0xcbbb9d5dc1059ed8,
        0x629a292a367cd507,
        0x9159015a3070dd17,
        0x152fecd8f70e5939,
        0x67332667ffc00b31,
        0x8eb44a8768581511,
        0xdb0c2e0d64f98fa7,
        0x47b5481dbefa4fa4,
    ];

    let ghost full_msg = block128@ + tail@;
    proof {
        reveal(crate::sha384::spec_sha384_blocks);
        reveal(crate::sha384::spec_sha384_iv);
        assert(state@ =~= crate::sha384::spec_sha384_iv());
        assert(full_msg.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(state@ == crate::sha384::spec_sha384_blocks(
            crate::sha384::spec_sha384_iv(),
            full_msg.subrange(0, 0),
        ));
    }

    sha384_compress_block(&mut state, block128);
    proof {
        assert(full_msg.subrange(0, 128) =~= block128@);
        crate::sha384::lemma_sha384_blocks_step(
            crate::sha384::spec_sha384_iv(),
            Seq::<u8>::empty(),
            block128@,
        );
        assert(crate::sha384::spec_sha384_blocks(
            crate::sha384::spec_sha384_iv(),
            Seq::<u8>::empty(),
        ) == crate::sha384::spec_sha384_iv());
        assert(state@ == crate::sha384::spec_sha384_blocks(
            crate::sha384::spec_sha384_iv(),
            full_msg.subrange(0, 128),
        ));
    }

    let n = tail.len();
    let mut off: usize = 0;
    while n - off >= 128
        invariant
            0 <= off <= n,
            off % 128 == 0,
            n == tail@.len(),
            full_msg == block128@ + tail@,
            state@ == crate::sha384::spec_sha384_blocks(
                crate::sha384::spec_sha384_iv(),
                full_msg.subrange(0, (off + 128) as int),
            ),
        decreases n - off,
    {
        sha384_compress_block(&mut state, &tail[off..off + 128]);
        proof {
            let prefix = full_msg.subrange(0, (off + 128) as int);
            let blk = tail@.subrange(off as int, (off + 128) as int);
            assert(full_msg.subrange((off + 128) as int, (off + 256) as int) =~= blk);
            crate::sha384::lemma_sha384_blocks_step(crate::sha384::spec_sha384_iv(), prefix, blk);
            assert(prefix + blk =~= full_msg.subrange(0, (off + 256) as int));
        }
        off = off + 128;
    }

    let tail_rem = vstd::slice::slice_subrange(tail, off, n);
    let rem = tail_rem.len();
    let mut pad = [0u8; 256];
    let mut i: usize = 0;
    while i < rem
        invariant
            0 <= i <= rem,
            rem < 128,
            off + rem == n,
            n == tail@.len(),
            tail_rem@ == tail@.subrange(off as int, n as int),
            forall|k: int| 0 <= k < (i as int) ==> pad@[k] == tail@[(off as int) + k],
            forall|k: int| (i as int) <= k < 256 ==> pad@[k] == 0u8,
        decreases rem - i,
    {
        let ghost prev_pad = pad@;
        // CT: prevent secret-dependent branch or compiler folding.
        pad[i] = crate::aead::ct_barrier_u8(tail_rem[i]);
        proof {
            assert forall|k: int| 0 <= k < (i + 1) as int implies pad@[k] == tail@[(off as int) + k] by {
                if k < i as int {
                    assert(pad@[k] == prev_pad[k]);
                }
            }
            assert forall|k: int| (i + 1) as int <= k < 256 implies pad@[k] == 0u8 by {
                assert(pad@[k] == prev_pad[k]);
            }
        }
        i += 1;
    }
    let ghost pad_before_80 = pad@;
    pad[rem] = 0x80;

    let total_bytes: u128 = (n as u128) + 128u128;
    let bit_len: u128 = total_bytes << 3;
    proof {
        lemma_bitlen_u128(n);
    }
    let bit_len_hi: u64 = (bit_len >> 64) as u64;
    let bit_len_lo: u64 = (bit_len & 0xffff_ffff_ffff_ffffu128) as u64;

    let ghost full_off: nat = ((off as int) + 128) as nat;
    proof {
        assert(full_msg.len() == (n as int) + 128);
        assert(full_off + rem == full_msg.len());
        assert(full_off % 128 == 0);
        assert forall|k: int| 0 <= k < (rem as int) implies pad@[k] == full_msg[(full_off as int) + k] by {
            assert(pad@[k] == pad_before_80[k]);
            assert(full_msg[(full_off as int) + k] == tail@[(off as int) + k]);
        }
        assert forall|k: int| (rem as int) + 1 <= k < 256 implies pad@[k] == 0u8 by {
            assert(pad@[k] == pad_before_80[k]);
        }
    }

    if rem < 112 {
        write_u64_be(&mut pad, 112, bit_len_hi);
        let ghost pad_after_hi = pad@;
        write_u64_be(&mut pad, 120, bit_len_lo);
        let ghost st_before = state@;
        sha384_compress_block(&mut state, &pad[0..128]);
        proof {
            assert(pad_after_hi.subrange(112, 120) =~= crate::sha384::spec_u64_be_bytes(bit_len_hi));
            assert(pad@.subrange(112, 120) =~= pad_after_hi.subrange(112, 120));
            assert(pad@.subrange(120, 128) =~= crate::sha384::spec_u64_be_bytes(bit_len_lo));
            lemma_pad_short_local(
                full_msg,
                full_off,
                rem,
                pad@,
                bit_len_hi,
                bit_len_lo,
                st_before,
                state@,
            );
        }
    } else {
        write_u64_be(&mut pad, 240, bit_len_hi);
        let ghost pad_after_hi = pad@;
        write_u64_be(&mut pad, 248, bit_len_lo);
        let ghost st_before = state@;
        sha384_compress_block(&mut state, &pad[0..128]);
        let ghost st_mid = state@;
        sha384_compress_block(&mut state, &pad[128..256]);
        proof {
            assert(pad_after_hi.subrange(240, 248) =~= crate::sha384::spec_u64_be_bytes(bit_len_hi));
            assert(pad@.subrange(240, 248) =~= pad_after_hi.subrange(240, 248));
            assert(pad@.subrange(248, 256) =~= crate::sha384::spec_u64_be_bytes(bit_len_lo));
            lemma_pad_long_local(
                full_msg,
                full_off,
                rem,
                pad@,
                bit_len_hi,
                bit_len_lo,
                st_before,
                st_mid,
                state@,
            );
        }
    }

    proof {
        lemma_sha384_blocks_len_local(
            crate::sha384::spec_sha384_iv(),
            crate::sha384::spec_sha384_pad(full_msg),
        );
    }
    let ghost st_final = state@;
    let mut out = [0u8; 48];
    let mut j: usize = 0;
    while j < 6
        invariant
            0 <= j <= 6,
            state@ == st_final,
            st_final == crate::sha384::spec_sha384_blocks(
                crate::sha384::spec_sha384_iv(),
                crate::sha384::spec_sha384_pad(full_msg),
            ),
            st_final.len() == 8,
            out@.len() == 48,
            forall|w: int|
                0 <= w < (j as int)
                    ==> #[trigger] out@.subrange(w * 8, w * 8 + 8) == crate::sha384::spec_u64_be_bytes(
                        st_final[w],
                    ),
        decreases 6 - j,
    {
        let ghost prev_out = out@;
        write_u64_be(&mut out, j * 8, state[j]);
        proof {
            let off8 = (j * 8) as int;
            assert(out@.subrange(off8, off8 + 8) =~= crate::sha384::spec_u64_be_bytes(st_final[j as int]));
            assert forall|w: int| 0 <= w < (j + 1) as int implies
                #[trigger] out@.subrange(w * 8, w * 8 + 8) == crate::sha384::spec_u64_be_bytes(st_final[w]) by {
                if w < j as int {
                    assert(out@.subrange(w * 8, w * 8 + 8) =~= prev_out.subrange(w * 8, w * 8 + 8));
                }
            }
        }
        j += 1;
    }
    proof {
        reveal(crate::sha384::spec_sha384);
        lemma_join_6x8_bytes_local(out@, st_final);
    }
    zeroize_slice(&mut pad);
    zeroize_u64x8(&mut state);
    out
}

/// Constant-time zeroization of an 8-word (`64`-byte) SHA-384 state array.
#[inline(never)]
pub fn zeroize_u64x8(buf: &mut [u64; 8])
    ensures
        forall|k: int| 0 <= k < 8 ==> final(buf)@[k] == 0u64,
{
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            forall|k: int| 0 <= k < i ==> buf@[k] == 0u64,
        decreases 8 - i,
    {
        // CT: prevent secret-dependent branch or compiler folding.
        buf[i] = ct_barrier_u64(0u64);
        i += 1;
    }
    let mut sink: u64 = 0;
    let mut j: usize = 0;
    while j < 8
        invariant
            0 <= j <= 8,
            forall|k: int| 0 <= k < 8 ==> buf@[k] == 0u64,
        decreases 8 - j,
    {
        sink = sink | buf[j];
        j += 1;
    }
    // CT: prevent secret-dependent branch or compiler folding.
    let _ = ct_barrier_u64(sink);
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

/// RFC 2104 / FIPS 198-1 HMAC-SHA384 (48-byte tag), zeroizing all key-derived buffers.
#[inline(never)]
/// @ct_contract(id = HmacSha384, dae_len(key = 48), len(msg = 1..=255), secret(key, msg))
pub fn hmac_sha384(key: &[u8], msg: &[u8]) -> (mac: [u8; 48])
    requires
        msg@.len() <= 0x1fff_ffff_ffff_ff7f_u64,
    ensures
        mac@.len() == 48,
        mac@ == spec_hmac_sha384(key@, msg@),
{
    let mut k_block = [0u8; 128];
    if key.len() > 128 {
        let mut kh = sha384(key);
        let mut i: usize = 0;
        while i < 48
            invariant
                0 <= i <= 48,
                kh@ == crate::sha384::spec_sha384(key@),
                forall|m: int| 0 <= m < i ==> k_block@[m] == kh@[m],
                forall|m: int| 48 <= m < 128 ==> k_block@[m] == 0u8,
            decreases 48 - i,
        {
            k_block[i] = kh[i];
            i += 1;
        }
        zeroize_slice(&mut kh);
        proof {
            crate::sha384::lemma_spec_sha384_len(key@);
            assert(k_block@ =~= spec_hmac_sha384_key_block(key@));
        }
    } else {
        let mut i: usize = 0;
        while i < key.len()
            invariant
                0 <= i <= key@.len(),
                key@.len() <= 128,
                forall|m: int| 0 <= m < i ==> k_block@[m] == key@[m],
                forall|m: int| (key@.len() as int) <= m < 128 ==> k_block@[m] == 0u8,
            decreases key@.len() - i,
        {
            k_block[i] = key[i];
            i += 1;
        }
        proof {
            assert(k_block@ =~= spec_hmac_sha384_key_block(key@));
        }
    }

    let mut ipad = [0x36u8; 128];
    let mut opad = [0x5cu8; 128];
    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            k_block@ == spec_hmac_sha384_key_block(key@),
            forall|m: int| 0 <= m < i ==> #[trigger] ipad@[m] == (k_block@[m] ^ 0x36u8),
            forall|m: int| 0 <= m < i ==> #[trigger] opad@[m] == (k_block@[m] ^ 0x5cu8),
        decreases 128 - i,
    {
        ipad[i] = k_block[i] ^ 0x36;
        opad[i] = k_block[i] ^ 0x5c;
        i += 1;
    }
    proof {
        assert(ipad@ =~= spec_hmac_sha384_xor_pad(spec_hmac_sha384_key_block(key@), 0x36u8));
        assert(opad@ =~= spec_hmac_sha384_xor_pad(spec_hmac_sha384_key_block(key@), 0x5cu8));
    }

    let mut inner_hash = sha384_prefix_block(&ipad, msg);
    let mac = sha384_prefix_block(&opad, &inner_hash);

    zeroize_slice(&mut k_block);
    zeroize_slice(&mut ipad);
    zeroize_slice(&mut opad);
    zeroize_slice(&mut inner_hash);
    mac
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn hex_val(b: u8) -> u8 {
        match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => panic!("invalid hex"),
        }
    }

    fn unhex_48(hex: &str) -> [u8; 48] {
        let b = hex.as_bytes();
        assert_eq!(b.len(), 96);
        let mut out = [0u8; 48];
        for i in 0..48 {
            out[i] = (hex_val(b[2 * i]) << 4) | hex_val(b[2 * i + 1]);
        }
        out
    }

    #[test]
    fn rfc4231_hmac_sha384_vectors() {
        // Case 1
        assert_eq!(
            hmac_sha384(&[0x0bu8; 20], b"Hi There"),
            unhex_48(
                "afd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59cfaea9ea9076ede7f4af152e8b2fa9cb6"
            ),
        );
        // Case 2
        assert_eq!(
            hmac_sha384(b"Jefe", b"what do ya want for nothing?"),
            unhex_48(
                "af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e8e2240ca5e69e2c78b3239ecfab21649"
            ),
        );
        // Case 3
        assert_eq!(
            hmac_sha384(&[0xaau8; 20], &[0xddu8; 50]),
            unhex_48(
                "88062608d3e6ad8a0aa2ace014c8a86f0aa635d947ac9febe83ef4e55966144b2a5ab39dc13814b94e3ab6e101a34f27"
            ),
        );
        // Case 4
        let mut k4 = [0u8; 25];
        for (i, b) in k4.iter_mut().enumerate() {
            *b = (i + 1) as u8;
        }
        assert_eq!(
            hmac_sha384(&k4, &[0xcdu8; 50]),
            unhex_48(
                "3e8a69b7783c25851933ab6290af6ca77a9981480850009cc5577c6e1f573b4e6801dd23c4a7d679ccf8a386c674cffb"
            ),
        );
        // Case 6 (131-byte key > 128-byte block)
        assert_eq!(
            hmac_sha384(
                &[0xaau8; 131],
                b"Test Using Larger Than Block-Size Key - Hash Key First",
            ),
            unhex_48(
                "4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c60c2ef6ab4030fe8296248df163f44952"
            ),
        );
        // Case 7 (131-byte key, 152-byte data)
        assert_eq!(
            hmac_sha384(
                &[0xaau8; 131],
                b"This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.",
            ),
            unhex_48("6617178e941f020d351e2f254e8fd32c602420feb0b8fb9adccebb82461e99c5a678cc31e799176d3860e6110c46523e"),
        );
    }

    #[test]
    fn hmac_sha384_block_boundaries() {
        assert_eq!(
            hmac_sha384(b"", b""),
            unhex_48(
                "6c1f2ee938fad2e24bd91298474382ca218c75db3d83e114b3d4367776d14d3551289e75e8209cd4b792302840234adc"
            ),
        );
        let mut k128 = [0u8; 128];
        for (i, b) in k128.iter_mut().enumerate() {
            *b = i as u8;
        }
        let mut m111 = [0u8; 111];
        for (i, b) in m111.iter_mut().enumerate() {
            *b = i as u8;
        }
        assert_eq!(
            hmac_sha384(&k128, &m111),
            unhex_48(
                "3086a252934a686924d0e226bfbd16a907c8ff9195eb5c02b0b7b2b795ff130be6d8003d753ecc63459e0981fba6fa47"
            ),
        );
        let mut m112 = [0u8; 112];
        for (i, b) in m112.iter_mut().enumerate() {
            *b = i as u8;
        }
        assert_eq!(
            hmac_sha384(&k128, &m112),
            unhex_48(
                "0fb52c617cb36ebebd6f95b22139682b7fcec0c0cd63e5f515ddb5ddd14d4a135b73b60952f977f058d979836208491f"
            ),
        );
        let mut k129 = [0u8; 129];
        for (i, b) in k129.iter_mut().enumerate() {
            *b = i as u8;
        }
        let mut m128 = [0u8; 128];
        for (i, b) in m128.iter_mut().enumerate() {
            *b = i as u8;
        }
        assert_eq!(
            hmac_sha384(&k129, &m128),
            unhex_48(
                "38f930c9a70d73956ea0cd31cd2270082f518752b3f2b26f985d69b66b79bf6764d3069b6c4692bf060194c49fa4fff6"
            ),
        );
        let mut m250 = [0u8; 250];
        for (i, b) in m250.iter_mut().enumerate() {
            *b = i as u8;
        }
        assert_eq!(
            hmac_sha384(&[0x5au8; 64], &m250),
            unhex_48(
                "ccee0f774e2c39b821664035edf4fe2f7ed0a9b3c691ff65ee837b9a9dbfc605ad8251dde3f8104fe2ad543f9750671c"
            ),
        );
    }
}
