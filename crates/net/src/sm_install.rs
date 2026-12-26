//! Verus-verified `UWSTLS02` P-384 Secret Manager bundle validation & atomic installation gate.

use vstd::prelude::*;

use uws_tls::TLS_CERT_KEY_P384;
use uws_tls::p384::{p384_public_key_uncompressed, p384_scalar_is_valid, zeroize_u8_48};
use uws_tls::x509::{X509_KEY_EC_P384, x509_parse_cert, x509_verify_hostname};
use uws_tls::{Secret, read_u16_be, read_u24_be};

#[cfg(verus_only)]
use uws_tls::math::spec_be_bytes_prefix;
#[cfg(verus_only)]
use uws_tls::p384::{
    spec_be48_val, spec_p384_affine_coords, spec_p384_g, spec_p384_n, spec_p384_scalar_mul,
};
#[cfg(verus_only)]
use uws_tls::x509::{X509CertParsed, spec_san_matches_hostname, spec_x509_cert_parsed_sound};

use crate::tls_conn::TlsServerConfig;

verus! {

/// Big-endian 24-bit unsigned integer read spec.
pub open spec fn spec_u24_be_net(buf: Seq<u8>, off: int) -> int {
    (buf[off] as int) * 65536 + (buf[off + 1] as int) * 256 + (buf[off + 2] as int)
}

/// Big-endian 16-bit unsigned integer read spec.
pub open spec fn spec_u16_be_net(buf: Seq<u8>, off: int) -> int {
    (buf[off] as int) * 256 + (buf[off + 1] as int)
}

/// Exact RFC 8446 §4.4.2 sequence of `1..=6` TLS 1.3 `CertificateEntry` items
/// (`u24 cert_len > 0 || cert_der || u16 ext_len || ext_bytes`) with zero trailing bytes.
pub open spec fn spec_tls13_cert_entries_well_formed_from(
    buf: Seq<u8>,
    pos: int,
    count: int,
) -> bool
    decreases (if pos <= buf.len() { buf.len() - pos } else { 0 }),
{
    if pos == buf.len() {
        1 <= count && count <= 6
    } else if pos < 0 || pos > buf.len() || count >= 6 || buf.len() - pos < 5 {
        false
    } else {
        let dlen = spec_u24_be_net(buf, pos);
        if dlen == 0 || dlen > buf.len() - pos - 5 {
            false
        } else {
            let ext_off = pos + 3 + dlen;
            let ext_len = spec_u16_be_net(buf, ext_off);
            let next_pos = ext_off + 2 + ext_len;
            next_pos <= buf.len()
                && spec_tls13_cert_entries_well_formed_from(buf, next_pos, count + 1)
        }
    }
}

/// Exact RFC 8446 §4.4.2 framing check for `chain_slice` (`1..=6144` bytes, `1..=6` entries).
pub open spec fn spec_tls13_cert_entries_well_formed(buf: Seq<u8>) -> bool {
    1 <= buf.len() && buf.len() <= 6144 && spec_tls13_cert_entries_well_formed_from(buf, 0, 0)
}

/// Parse and strictly validate TLS 1.3 `CertificateEntry` framing over `chain_slice`.
/// On `Some((leaf_start, leaf_end))`, returns the leaf DER bounds (`leaf_start == 3`) and proves
/// `spec_tls13_cert_entries_well_formed(chain_slice@)`.
#[inline(never)]
fn parse_one_cert_entry(buf: &[u8], pos: usize) -> (res: Option<(usize, usize)>)
    requires
        pos <= buf@.len(),
        buf@.len() <= 6144,
    ensures
        res matches Some((dlen, next_pos)) ==> (
            pos + 5 <= buf@.len()
                && dlen == spec_u24_be_net(buf@, pos as int)
                && 0 < dlen
                && dlen <= buf@.len() - pos - 5
                && next_pos == pos + 3 + dlen + 2 + spec_u16_be_net(buf@, pos as int + 3 + dlen as int)
                && pos < next_pos
                && next_pos <= buf@.len()
        ),
        res is None ==> (
            buf@.len() - pos < 5
                || spec_u24_be_net(buf@, pos as int) == 0
                || spec_u24_be_net(buf@, pos as int) > buf@.len() - pos - 5
                || (pos as int) + 3 + spec_u24_be_net(buf@, pos as int) + 2
                    + spec_u16_be_net(buf@, (pos as int) + 3 + spec_u24_be_net(buf@, pos as int))
                    > buf@.len()
        ),
{
    let total = buf.len();
    if pos > total || total - pos < 5 {
        return None;
    }
    let dlen = read_u24_be(buf, pos);
    if dlen == 0 || dlen > total - pos - 5 {
        return None;
    }
    // Keep `ext_off` opaque to LLVM so the bounds check below cannot be folded into a
    // disjoint-bits `or` expression that hides `ext_off <= total` from the M2 binary verifier.
    let ext_off = uws_tls::aead::ct_barrier_u64((pos + 3 + dlen) as u64) as usize;
    if ext_off > total || total - ext_off < 2 {
        return None;
    }
    let ext_len = read_u16_be(buf, ext_off) as usize;
    if ext_len > total - ext_off - 2 {
        return None;
    }
    let next_pos = ext_off + 2 + ext_len;
    if next_pos > total {
        return None;
    }
    Some((dlen, next_pos))
}

#[inline(never)]
pub fn parse_cert_entries_framing(chain_slice: &[u8]) -> (res: Option<(usize, usize)>)
    ensures
        res matches Some((leaf_start, leaf_end)) ==> (
            spec_tls13_cert_entries_well_formed(chain_slice@)
                && leaf_start == 3
                && 3 < leaf_end
                && leaf_end + 2 <= chain_slice@.len()
                && leaf_end - 3 == spec_u24_be_net(chain_slice@, 0)
        ),
{
    let total = chain_slice.len();
    if total < 5 || total > 6144 {
        return None;
    }
    let (leaf_dlen, mut pos) = match parse_one_cert_entry(chain_slice, 0) {
        Some(v) => v,
        None => return None,
    };
    let leaf_end = 3 + leaf_dlen;
    let mut count: usize = 1;

    while pos < total
        invariant
            0 < pos <= total,
            total == chain_slice@.len(),
            5 <= total <= 6144,
            1 <= count <= 6,
            3 < leaf_end && leaf_end + 2 <= total,
            leaf_end - 3 == spec_u24_be_net(chain_slice@, 0),
            spec_tls13_cert_entries_well_formed(chain_slice@)
                <==> spec_tls13_cert_entries_well_formed_from(chain_slice@, pos as int, count as int),
        decreases total - pos,
    {
        if count >= 6 {
            return None;
        }
        let (_dlen, next_pos) = match parse_one_cert_entry(chain_slice, pos) {
            Some(v) => v,
            None => return None,
        };
        pos = next_pos;
        count += 1;
    }
    Some((3, leaf_end))
}

pub open spec fn spec_ascii_lower_byte(b: u8) -> u8 {
    if b >= 0x41u8 && b <= 0x5au8 {
        (b + 32) as u8
    } else {
        b
    }
}

pub open spec fn spec_eq_ascii_ci_at(haystack: Seq<u8>, needle: Seq<u8>, off: int) -> bool {
    0 <= off
        && off + needle.len() <= haystack.len()
        && forall|k: int|
            0 <= k < needle.len()
                ==> spec_ascii_lower_byte(#[trigger] haystack[off + k])
                    == spec_ascii_lower_byte(needle[k])
}

pub open spec fn spec_contains_ascii_ci(haystack: Seq<u8>, needle: Seq<u8>) -> bool {
    exists|off: int| #[trigger] spec_eq_ascii_ci_at(haystack, needle, off)
}

#[inline]
fn ascii_lower_byte(b: u8) -> (r: u8)
    ensures
        r == spec_ascii_lower_byte(b),
{
    if b >= b'A' && b <= b'Z' {
        b + 32
    } else {
        b
    }
}

#[inline(never)]
fn contains_ascii_ci(haystack: &[u8], needle: &[u8]) -> (found: bool)
    ensures
        found <==> spec_contains_ascii_ci(haystack@, needle@),
{
    let hlen = haystack.len();
    let nlen = needle.len();
    if nlen == 0 {
        proof {
            assert(spec_eq_ascii_ci_at(haystack@, needle@, 0));
        }
        return true;
    }
    if nlen > hlen {
        return false;
    }
    let max_off = hlen - nlen;
    let mut off: usize = 0;
    while off <= max_off
        invariant
            0 <= off <= max_off + 1,
            max_off == hlen - nlen,
            hlen == haystack@.len(),
            nlen == needle@.len(),
            nlen > 0,
            forall|prev: int|
                0 <= prev < off as int ==> !#[trigger] spec_eq_ascii_ci_at(haystack@, needle@, prev),
        decreases max_off + 1 - off,
    {
        let mut k: usize = 0;
        let mut matched = true;
        while k < nlen
            invariant_except_break
                matched,
            invariant
                0 <= k <= nlen,
                off <= max_off,
                max_off == hlen - nlen,
                hlen == haystack@.len(),
                nlen == needle@.len(),
                forall|j: int|
                    0 <= j < k as int
                        ==> spec_ascii_lower_byte(#[trigger] haystack@[off as int + j])
                            == spec_ascii_lower_byte(needle@[j]),
            ensures
                !matched ==> !spec_eq_ascii_ci_at(haystack@, needle@, off as int),
                matched ==> k == nlen,
            decreases nlen - k,
        {
            if ascii_lower_byte(haystack[off + k]) != ascii_lower_byte(needle[k]) {
                matched = false;
                break;
            }
            k += 1;
        }
        if matched {
            proof {
                assert(spec_eq_ascii_ci_at(haystack@, needle@, off as int));
            }
            return true;
        }
        if off == max_off {
            proof {
                assert(!spec_contains_ascii_ci(haystack@, needle@)) by {
                    assert forall|prev: int|
                        #[trigger] spec_eq_ascii_ci_at(haystack@, needle@, prev) implies false by {
                        if prev < off as int {
                            assert(!spec_eq_ascii_ci_at(haystack@, needle@, prev));
                        } else if prev == off as int {
                            assert(!spec_eq_ascii_ci_at(haystack@, needle@, off as int));
                        }
                    }
                };
            }
            return false;
        }
        off += 1;
    }
    false
}

pub open spec fn spec_staging_tag() -> Seq<u8> {
    seq![0x28u8, 0x73, 0x74, 0x61, 0x67, 0x69, 0x6e, 0x67, 0x29] // "(staging)"
}

pub open spec fn spec_fake_le_tag() -> Seq<u8> {
    seq![0x66u8, 0x61, 0x6b, 0x65, 0x20, 0x6c, 0x65] // "fake le"
}

/// Detect Let's Encrypt staging markers (`"(staging)"` or `"fake le"`, ASCII case-insensitive).
pub open spec fn spec_cert_entries_contain_staging_ca(entries: Seq<u8>) -> bool {
    spec_contains_ascii_ci(entries, spec_staging_tag())
        || spec_contains_ascii_ci(entries, spec_fake_le_tag())
}

/// Executable staging-CA marker detector matching `spec_cert_entries_contain_staging_ca`.
#[inline(never)]
pub fn cert_entries_contain_staging_ca_net(entries: &[u8]) -> (is_staging: bool)
    ensures
        is_staging <==> spec_cert_entries_contain_staging_ca(entries@),
{
    let staging_tag: [u8; 9] = [0x28, 0x73, 0x74, 0x61, 0x67, 0x69, 0x6e, 0x67, 0x29];
    let fake_le_tag: [u8; 7] = [0x66, 0x61, 0x6b, 0x65, 0x20, 0x6c, 0x65];
    proof {
        assert(staging_tag@ =~= spec_staging_tag());
        assert(fake_le_tag@ =~= spec_fake_le_tag());
    }
    contains_ascii_ci(entries, &staging_tag) || contains_ascii_ci(entries, &fake_le_tag)
}

#[inline(never)]
fn ct_eq_97(a: &[u8; 97], b: &[u8; 97]) -> (eq: bool)
    ensures
        eq <==> a@ == b@,
{
    let mut diff: u8 = 0;
    let mut i: usize = 0;
    while i < 97
        invariant
            0 <= i <= 97,
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i as int ==> a@[k] == b@[k]),
        decreases 97 - i,
    {
        let ai = a[i];
        let bi = b[i];
        proof {
            assert(((diff | (ai ^ bi)) == 0u8) <==> (diff == 0u8 && ai == bi)) by (bit_vector);
        }
        diff = diff | (ai ^ bi);
        i += 1;
    }
    if diff == 0 {
        proof {
            assert(a@ =~= b@);
        }
        true
    } else {
        false
    }
}

/// Predicate binding the parsed leaf X.509v3 certificate inside `chain_slice[3..leaf_end]`
/// to `cert_priv`, `not_after_unix`, `expected_domain`, and `now_unix_secs`.
pub open spec fn spec_sm_bundle_leaf_valid(
    chain_slice: Seq<u8>,
    cert_priv: Seq<u8>,
    not_after_unix: u64,
    expected_domain: Seq<u8>,
    now_unix_secs: u64,
    leaf_end: int,
    leaf: X509CertParsed,
) -> bool {
    let clen = chain_slice.len();
    &&& 3 < leaf_end
    &&& leaf_end + 2 <= clen
    &&& leaf_end - 3 == spec_u24_be_net(chain_slice, 0)
    &&& {
        let leaf_der = chain_slice.subrange(3, leaf_end);
        &&& spec_x509_cert_parsed_sound(leaf_der, leaf)
        &&& leaf.pub_key.alg == X509_KEY_EC_P384
        &&& leaf.pub_key.p384@[0] == 0x04u8
        &&& (
            spec_be_bytes_prefix(leaf.pub_key.p384@.subrange(1, 49), 48),
            spec_be_bytes_prefix(leaf.pub_key.p384@.subrange(49, 97), 48),
        ) == spec_p384_affine_coords(
            spec_p384_scalar_mul(spec_be_bytes_prefix(cert_priv, 48), spec_p384_g()),
        )
        &&& !leaf.is_ca
        &&& (leaf.has_key_usage ==> leaf.ku_digital_sig)
        &&& (leaf.has_eku ==> leaf.eku_server_auth)
        &&& leaf.has_san
        &&& leaf.not_after == not_after_unix
        &&& leaf.not_before <= now_unix_secs <= leaf.not_after
        &&& (expected_domain.len() > 0 ==> spec_san_matches_hostname(
            leaf_der.subrange(leaf.san_start as int, leaf.san_end as int),
            expected_domain,
        ))
    }
}

/// Validate a `UWSTLS02` P-384 Secret Manager bundle and atomically install it into `tls_cfg`.
///
/// Proves:
/// - On `false`: `*final(tls_cfg) == *old(tls_cfg)` (strict atomic rollback; never half-installed).
/// - On `true`:
///   - `1 <= spec_be48_val(cert_priv) < spec_p384_n()`;
///   - `chain_slice` is an exact RFC 8446 `CertificateEntry` list (`1..=6` entries, `<= 6144` B);
///   - the leaf X.509v3 certificate parses soundly (`spec_x509_cert_parsed_sound`) with P-384 SPKI
///     equal to `[d]G` (`spec_p384_scalar_mul`);
///   - `!leaf.is_ca`, `KeyUsage` (`digitalSignature`) and `EKU` (`serverAuth`) hold when present;
///   - `not_after_unix > 0 && leaf.not_after == not_after_unix`;
///   - `now_unix_secs > 0 && leaf.not_before <= now_unix_secs <= leaf.not_after`;
///   - `leaf.has_san`, and when `expected_domain` is non-empty, `SubjectAltName` matches it;
///   - when `!allow_staging_ca`, `chain_slice` contains no Let's Encrypt staging markers;
///   - `tls_cfg` now holds `chain_slice` (zero-padded to 6144 B), `TLS_CERT_KEY_P384`, and
///     `cert_priv` in `tls_cfg.vault`, preserving `server_random` and all other vault secrets.
#[inline(never)]
pub fn validate_and_install_p384_sm_bundle(
    tls_cfg: &mut TlsServerConfig,
    cert_priv: &[u8; 48],
    not_after_unix: u64,
    chain_slice: &[u8],
    expected_domain: &[u8],
    now_unix_secs: u64,
    allow_staging_ca: bool,
) -> (installed: bool)
    ensures
        !installed ==> *final(tls_cfg) == *old(tls_cfg),
        installed ==> ({
            let clen = chain_slice@.len();
            &&& 1 <= clen <= 6144
            &&& spec_tls13_cert_entries_well_formed(chain_slice@)
            &&& 1 <= spec_be48_val(cert_priv) && spec_be48_val(cert_priv) < spec_p384_n()
            &&& not_after_unix > 0
            &&& now_unix_secs > 0
            &&& (!allow_staging_ca ==> !spec_cert_entries_contain_staging_ca(chain_slice@))
            &&& (exists|leaf_end: int, leaf: X509CertParsed|
                #[trigger] spec_sm_bundle_leaf_valid(
                    chain_slice@,
                    cert_priv@,
                    not_after_unix,
                    expected_domain@,
                    now_unix_secs,
                    leaf_end,
                    leaf,
                ))
            &&& final(tls_cfg).wf()
            &&& final(tls_cfg).cert_len == clen
            &&& final(tls_cfg).cert_key_alg == TLS_CERT_KEY_P384
            &&& final(tls_cfg).cert_der@.subrange(0, clen as int) == chain_slice@
            &&& (forall|k: int| clen <= k < 6144 ==> final(tls_cfg).cert_der@[k] == 0u8)
            &&& final(tls_cfg).server_random == old(tls_cfg).server_random
            &&& final(tls_cfg).vault == old(tls_cfg).vault.spec_with_cert_priv(*cert_priv)
            &&& final(tls_cfg).vault.spec_cert_priv() == *cert_priv
        }),
{
    if not_after_unix == 0 || now_unix_secs == 0 {
        return false;
    }
    let (leaf_start, leaf_end) = match parse_cert_entries_framing(chain_slice) {
        Some(bounds) => bounds,
        None => return false,
    };
    let clen = chain_slice.len();
    if clen == 0 || clen > tls_cfg.cert_der.len() || leaf_start > leaf_end || leaf_end > clen {
        return false;
    }

    let mut cert_priv_scalar = *cert_priv;
    if !p384_scalar_is_valid(&cert_priv_scalar) {
        zeroize_u8_48(&mut cert_priv_scalar);
        return false;
    }
    let pub_key = p384_public_key_uncompressed(&cert_priv_scalar);

    let leaf_der = &chain_slice[leaf_start..leaf_end];
    let leaf = match x509_parse_cert(leaf_der) {
        Some(c) => c,
        None => {
            zeroize_u8_48(&mut cert_priv_scalar);
            return false;
        }
    };
    if leaf.pub_key.alg != X509_KEY_EC_P384 || !ct_eq_97(&leaf.pub_key.p384, &pub_key) {
        zeroize_u8_48(&mut cert_priv_scalar);
        return false;
    }
    if leaf.is_ca {
        zeroize_u8_48(&mut cert_priv_scalar);
        return false;
    }
    if leaf.has_key_usage && !leaf.ku_digital_sig {
        zeroize_u8_48(&mut cert_priv_scalar);
        return false;
    }
    if leaf.has_eku && !leaf.eku_server_auth {
        zeroize_u8_48(&mut cert_priv_scalar);
        return false;
    }
    if !leaf.has_san {
        zeroize_u8_48(&mut cert_priv_scalar);
        return false;
    }
    if leaf.not_after != not_after_unix
        || now_unix_secs < leaf.not_before
        || now_unix_secs > leaf.not_after
    {
        zeroize_u8_48(&mut cert_priv_scalar);
        return false;
    }
    if expected_domain.len() > 0 && !x509_verify_hostname(leaf_der, &leaf, expected_domain) {
        zeroize_u8_48(&mut cert_priv_scalar);
        return false;
    }
    if !allow_staging_ca && cert_entries_contain_staging_ca_net(chain_slice) {
        zeroize_u8_48(&mut cert_priv_scalar);
        return false;
    }

    // All checks passed: commit atomically into `tls_cfg`.
    let mut i: usize = 0;
    while i < clen
        invariant
            0 <= i <= clen,
            clen == chain_slice@.len(),
            1 <= clen <= 6144,
            tls_cfg.server_random == old(tls_cfg).server_random,
            tls_cfg.vault == old(tls_cfg).vault,
            forall|k: int| 0 <= k < i as int ==> #[trigger] tls_cfg.cert_der@[k] == chain_slice@[k],
        decreases clen - i,
    {
        tls_cfg.cert_der[i] = chain_slice[i];
        i += 1;
    }
    let mut z: usize = clen;
    while z < 6144
        invariant
            clen <= z <= 6144,
            clen == chain_slice@.len(),
            1 <= clen <= 6144,
            tls_cfg.server_random == old(tls_cfg).server_random,
            tls_cfg.vault == old(tls_cfg).vault,
            forall|k: int| 0 <= k < clen as int ==> #[trigger] tls_cfg.cert_der@[k] == chain_slice@[k],
            forall|k: int| clen as int <= k < z as int ==> #[trigger] tls_cfg.cert_der@[k] == 0u8,
        decreases 6144 - z,
    {
        tls_cfg.cert_der[z] = 0;
        z += 1;
    }
    tls_cfg.cert_len = clen;
    tls_cfg.cert_key_alg = TLS_CERT_KEY_P384;
    let ghost saved_cert_priv = *cert_priv;
    proof {
        assert(cert_priv_scalar == saved_cert_priv);
    }
    tls_cfg
        .vault
        .replace_cert_priv(&Secret::new(cert_priv_scalar));
    zeroize_u8_48(&mut cert_priv_scalar);

    proof {
        assert(tls_cfg.cert_der@.subrange(0, clen as int) =~= chain_slice@);
        assert(leaf_der@ =~= chain_slice@.subrange(3, leaf_end as int));
        assert(leaf.pub_key.p384@ == pub_key@);
        assert(leaf.pub_key.p384@.subrange(1, 49) =~= pub_key@.subrange(1, 49));
        assert(leaf.pub_key.p384@.subrange(49, 97) =~= pub_key@.subrange(49, 97));
        assert(spec_sm_bundle_leaf_valid(
            chain_slice@,
            cert_priv@,
            not_after_unix,
            expected_domain@,
            now_unix_secs,
            leaf_end as int,
            leaf,
        ));
    }
    true
}

} // verus!
