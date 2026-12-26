//! The uws content table: an immutable, sorted index of static responses
//! that is baked into the kernel image at build time.
//!
//! # Layout (all integers little-endian)
//!
//! ```text
//! offset  size  field
//! 0       4     magic  = b"UWSC"
//! 4       4     version = 1
//! 8       4     entry count N
//! 12      4     reserved (0)
//! 16      40*N  entry table, strictly ascending by path bytes
//! ...           data region (paths, header blocks, bodies)
//!
//! entry = 5 x (offset: u32, length: u32) ranges into the blob:
//!   [0] path          non-empty, starts with '/'
//!   [1] headers       pre-rendered "Name: value\r\n" lines
//!   [2] identity body
//!   [3] gzip body     (length 0 = absent)
//!   [4] brotli body   (length 0 = absent)
//! ```
//!
//! # Verification
//!
//! The parser and lookup are verified with Verus (`cargo xtask verify`):
//! * [`Content::parse`] accepts a blob **iff** it satisfies [`valid`];
//! * every exec function is free of panics, overflow and out-of-bounds access;
//! * [`Content::find`] returns `Some(i)` iff entry `i`'s path equals the key,
//!   and `None` iff no entry has that path;
//! * [`Content::entry`] returns exactly the byte ranges described by the spec.
//!
//! The encoder (`alloc` feature) is unverified host tooling; anything it
//! produces is re-checked by the verified parser at boot.

#![no_std]
#![forbid(unsafe_code)]
// `verus!` expands `global size_of ...` into a braced expression.
#![allow(unused_braces)]

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "alloc")]
mod encode;
#[cfg(feature = "alloc")]
pub use encode::{EncodeEntry, EncodeError, encode};

use vstd::prelude::*;

verus! {

global size_of usize == 8;

/// `b"UWSC"` read as a little-endian `u32`.
pub const MAGIC: u32 = 0x4353_5755;
pub const VERSION: u32 = 1;
pub const HEADER_LEN: usize = 16;
pub const ENTRY_LEN: usize = 40;
/// Number of (offset, length) ranges per entry.
pub const NUM_RANGES: usize = 5;

pub const R_PATH: usize = 0;
pub const R_HEADERS: usize = 1;
pub const R_IDENTITY: usize = 2;
pub const R_GZIP: usize = 3;
pub const R_BR: usize = 4;

// ---------------------------------------------------------------------------
// Specification
// ---------------------------------------------------------------------------

/// Little-endian `u32` at byte offset `off`.
pub open spec fn spec_u32(b: Seq<u8>, off: int) -> u32 {
    (b[off] as u32) | ((b[off + 1] as u32) << 8u32) | ((b[off + 2] as u32) << 16u32) | ((
    b[off + 3] as u32) << 24u32)
}

pub open spec fn count(b: Seq<u8>) -> int {
    spec_u32(b, 8) as int
}

pub open spec fn entry_base(i: int) -> int {
    16 + i * 40
}

pub open spec fn range_off(b: Seq<u8>, i: int, r: int) -> int {
    spec_u32(b, entry_base(i) + 8 * r) as int
}

pub open spec fn range_len(b: Seq<u8>, i: int, r: int) -> int {
    spec_u32(b, entry_base(i) + 8 * r + 4) as int
}

pub open spec fn range_ok(b: Seq<u8>, i: int, r: int) -> bool {
    range_off(b, i, r) + range_len(b, i, r) <= b.len()
}

pub open spec fn range_bytes(b: Seq<u8>, i: int, r: int) -> Seq<u8> {
    b.subrange(range_off(b, i, r), range_off(b, i, r) + range_len(b, i, r))
}

pub open spec fn path_of(b: Seq<u8>, i: int) -> Seq<u8> {
    range_bytes(b, i, R_PATH as int)
}

pub open spec fn entry_ok(b: Seq<u8>, i: int) -> bool {
    &&& forall|r: int| 0 <= r < NUM_RANGES ==> #[trigger] range_ok(b, i, r)
    &&& range_len(b, i, R_PATH as int) > 0
    &&& b[range_off(b, i, R_PATH as int)] == 0x2fu8  // '/'

}

/// `a` and `b` agree on `[0, k)` and differ in `a`'s favour at `k`.
pub open spec fn lt_at(a: Seq<u8>, b: Seq<u8>, k: int) -> bool {
    &&& 0 <= k <= a.len()
    &&& k <= b.len()
    &&& forall|j: int| 0 <= j < k ==> a[j] == b[j]
    &&& (k == a.len() && k < b.len()) || (k < a.len() && k < b.len() && a[k] < b[k])
}

/// Strict lexicographic order on byte strings.
pub open spec fn seq_lt(a: Seq<u8>, b: Seq<u8>) -> bool {
    exists|k: int| lt_at(a, b, k)
}

pub open spec fn sorted(b: Seq<u8>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < count(b) ==> seq_lt(#[trigger] path_of(b, i), #[trigger] path_of(b, j))
}

/// A well-formed content blob.
pub open spec fn valid(b: Seq<u8>) -> bool {
    &&& HEADER_LEN <= b.len()
    &&& spec_u32(b, 0) == MAGIC
    &&& spec_u32(b, 4) == VERSION
    &&& entry_base(count(b)) <= b.len()
    &&& forall|i: int| 0 <= i < count(b) ==> #[trigger] entry_ok(b, i)
    &&& sorted(b)
}

// ---------------------------------------------------------------------------
// Lemmas about the order
// ---------------------------------------------------------------------------

pub proof fn lemma_lt_irreflexive(a: Seq<u8>)
    ensures
        !seq_lt(a, a),
{
}

pub proof fn lemma_lt_asymmetric(a: Seq<u8>, b: Seq<u8>)
    requires
        seq_lt(a, b),
    ensures
        !seq_lt(b, a),
{
    if seq_lt(b, a) {
        let k1 = choose|k: int| lt_at(a, b, k);
        let k2 = choose|k: int| lt_at(b, a, k);
        if k1 < k2 {
            assert(b[k1] == a[k1]);
        } else if k2 < k1 {
            assert(a[k2] == b[k2]);
        }
    }
}

pub proof fn lemma_lt_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        seq_lt(a, b),
        seq_lt(b, c),
    ensures
        seq_lt(a, c),
{
    let k1 = choose|k: int| lt_at(a, b, k);
    let k2 = choose|k: int| lt_at(b, c, k);
    if k1 < k2 {
        assert(b[k1] == c[k1]);
        assert forall|j: int| 0 <= j < k1 implies a[j] == c[j] by {
            assert(b[j] == c[j]);
        }
        assert(lt_at(a, c, k1));
    } else if k2 < k1 {
        assert(a[k2] == b[k2]);
        assert forall|j: int| 0 <= j < k2 implies a[j] == c[j] by {
            assert(a[j] == b[j]);
        }
        assert(lt_at(a, c, k2));
    } else {
        assert forall|j: int| 0 <= j < k1 implies a[j] == c[j] by {
            assert(a[j] == b[j]);
            assert(b[j] == c[j]);
        }
        assert(lt_at(a, c, k1));
    }
}

// ---------------------------------------------------------------------------
// Low-level readers
// ---------------------------------------------------------------------------

fn read_u32(b: &[u8], off: usize) -> (r: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        r == spec_u32(b@, off as int),
{
    (b[off] as u32) | ((b[off + 1] as u32) << 8u32) | ((b[off + 2] as u32) << 16u32) | ((b[off
        + 3] as u32) << 24u32)
}

#[inline(never)]
fn range_at(b: &[u8], i: usize, r: usize) -> (res: (usize, usize))
    requires
        entry_base(i as int) + 40 <= b@.len(),
        r < NUM_RANGES,
    ensures
        res.0 as int == range_off(b@, i as int, r as int),
        res.1 as int == range_len(b@, i as int, r as int),
{
    let blen = b.len();
    assert(16 + i * 40 + 40 <= blen);
    let base = 16 + i * 40 + 8 * r;
    if blen < 8 || base > blen - 8 {
        return (0, 0);
    }
    (read_u32(b, base) as usize, read_u32(b, base + 4) as usize)
}

#[inline(never)]
fn bytes_at(b: &[u8], i: usize, r: usize) -> (out: &[u8])
    requires
        entry_base(i as int) + 40 <= b@.len(),
        r < NUM_RANGES,
        range_ok(b@, i as int, r as int),
    ensures
        out@ == range_bytes(b@, i as int, r as int),
{
    let (raw_off, raw_len) = range_at(b, i, r);
    let off = if raw_off < b.len() { raw_off } else { b.len() };
    let rem = b.len() - off;
    let len = if raw_len < rem { raw_len } else { rem };
    let tail = &b[off..];
    let out = &tail[..len];
    assert(out@ =~= range_bytes(b@, i as int, r as int));
    out
}

fn check_entry(b: &[u8], i: usize) -> (ok: bool)
    requires
        entry_base(i as int) + 40 <= b@.len(),
    ensures
        ok == entry_ok(b@, i as int),
{
    let mut r: usize = 0;
    while r < NUM_RANGES
        invariant
            r <= NUM_RANGES,
            entry_base(i as int) + 40 <= b@.len(),
            forall|q: int| 0 <= q < r ==> #[trigger] range_ok(b@, i as int, q),
        decreases NUM_RANGES - r,
    {
        let (off, len) = range_at(b, i, r);
        if off > b.len() || len > b.len() - off {
            assert(!range_ok(b@, i as int, r as int));
            return false;
        }
        r += 1;
    }
    let (off, len) = range_at(b, i, R_PATH);
    assert(range_ok(b@, i as int, R_PATH as int));
    if len == 0 {
        return false;
    }
    b[off] == 0x2fu8
}

/// Three-way lexicographic comparison of byte strings.
pub fn compare(a: &[u8], b: &[u8]) -> (r: i8)
    ensures
        (r == 0) == (a@ == b@),
        (r < 0) == seq_lt(a@, b@),
        (r > 0) == seq_lt(b@, a@),
{
    proof {
        lemma_lt_irreflexive(a@);
        lemma_lt_irreflexive(b@);
    }
    let n = if a.len() < b.len() {
        a.len()
    } else {
        b.len()
    };
    let mut i: usize = 0;
    while i < n
        invariant
            n <= a@.len(),
            n <= b@.len(),
            n == a@.len() || n == b@.len(),
            i <= n,
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases n - i,
    {
        if a[i] != b[i] {
            if a[i] < b[i] {
                assert(lt_at(a@, b@, i as int));
                proof {
                    lemma_lt_asymmetric(a@, b@);
                }
                return -1;
            } else {
                assert(lt_at(b@, a@, i as int));
                proof {
                    lemma_lt_asymmetric(b@, a@);
                }
                return 1;
            }
        }
        i += 1;
    }
    if a.len() < b.len() {
        assert(lt_at(a@, b@, n as int));
        proof {
            lemma_lt_asymmetric(a@, b@);
        }
        -1
    } else if a.len() > b.len() {
        assert(lt_at(b@, a@, n as int));
        proof {
            lemma_lt_asymmetric(b@, a@);
        }
        1
    } else {
        assert(a@ =~= b@);
        0
    }
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

/// A validated content blob.
pub struct Content<'a> {
    blob: &'a [u8],
    count: usize,
}

/// One static response.
pub struct Entry<'a> {
    pub path: &'a [u8],
    pub headers: &'a [u8],
    pub identity: &'a [u8],
    pub gzip: Option<&'a [u8]>,
    pub br: Option<&'a [u8]>,
}

impl<'a> Content<'a> {
    pub closed spec fn wf(&self) -> bool {
        valid(self.blob@) && self.count as int == count(self.blob@)
    }

    /// The underlying bytes.
    pub closed spec fn bytes(&self) -> Seq<u8> {
        self.blob@
    }

    /// Validate `blob`. Succeeds exactly when `valid(blob@)`.
    pub fn parse(blob: &'a [u8]) -> (r: Option<Content<'a>>)
        ensures
            r matches Some(c) ==> c.wf() && c.bytes() == blob@,
            r is None ==> !valid(blob@),
    {
        if blob.len() < HEADER_LEN {
            return None;
        }
        if read_u32(blob, 0) != MAGIC || read_u32(blob, 4) != VERSION {
            return None;
        }
        let n = read_u32(blob, 8) as usize;
        if n > (blob.len() - HEADER_LEN) / ENTRY_LEN {
            return None;
        }
        assert(entry_base(n as int) <= blob@.len());
        let mut i: usize = 0;
        while i < n
            invariant
                HEADER_LEN <= blob@.len(),
                spec_u32(blob@, 0) == MAGIC,
                spec_u32(blob@, 4) == VERSION,
                n as int == count(blob@),
                entry_base(n as int) <= blob@.len(),
                i <= n,
                forall|k: int| 0 <= k < i ==> #[trigger] entry_ok(blob@, k),
                forall|k: int, l: int|
                    0 <= k < l < i ==> seq_lt(
                        #[trigger] path_of(blob@, k),
                        #[trigger] path_of(blob@, l),
                    ),
            decreases n - i,
        {
            if !check_entry(blob, i) {
                return None;
            }
            if i > 0 {
                assert(entry_ok(blob@, i - 1));
                let prev = bytes_at(blob, i - 1, R_PATH);
                let cur = bytes_at(blob, i, R_PATH);
                if compare(prev, cur) >= 0 {
                    assert(!seq_lt(path_of(blob@, i - 1), path_of(blob@, i as int)));
                    return None;
                }
                proof {
                    assert forall|k: int, l: int| 0 <= k < l < i + 1 implies seq_lt(
                        #[trigger] path_of(blob@, k),
                        #[trigger] path_of(blob@, l),
                    ) by {
                        if l == i && k < i - 1 {
                            lemma_lt_transitive(
                                path_of(blob@, k),
                                path_of(blob@, i - 1),
                                path_of(blob@, i as int),
                            );
                        }
                    }
                }
            }
            i += 1;
        }
        Some(Content { blob, count: n })
    }

    pub fn len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n as int == count(self.bytes()),
    {
        self.count
    }

    pub fn is_empty(&self) -> (e: bool)
        requires
            self.wf(),
        ensures
            e == (count(self.bytes()) == 0),
    {
        self.count == 0
    }

    fn path(&self, i: usize) -> (p: &'a [u8])
        requires
            self.wf(),
            i < self.count,
        ensures
            p@ == path_of(self.blob@, i as int),
    {
        assert(entry_ok(self.blob@, i as int));
        assert(range_ok(self.blob@, i as int, R_PATH as int));
        bytes_at(self.blob, i, R_PATH)
    }

    /// Binary search for the entry whose path is exactly `key`.
    pub fn find(&self, key: &[u8]) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            match r {
                Some(i) => i < count(self.bytes()) && path_of(self.bytes(), i as int) == key@,
                None => forall|i: int|
                    0 <= i < count(self.bytes()) ==> path_of(self.bytes(), i) != key@,
            },
    {
        let ghost b = self.blob@;
        let mut lo: usize = 0;
        let mut hi: usize = self.count;
        while lo < hi
            invariant
                self.wf(),
                b == self.blob@,
                lo <= hi <= self.count,
                forall|i: int| 0 <= i < lo ==> seq_lt(#[trigger] path_of(b, i), key@),
                forall|i: int| hi <= i < self.count ==> seq_lt(key@, #[trigger] path_of(b, i)),
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let p = self.path(mid);
            let c = compare(p, key);
            if c == 0 {
                return Some(mid);
            } else if c < 0 {
                proof {
                    assert forall|i: int| 0 <= i < mid + 1 implies seq_lt(
                        #[trigger] path_of(b, i),
                        key@,
                    ) by {
                        if i < mid {
                            assert(seq_lt(path_of(b, i), path_of(b, mid as int)));
                            lemma_lt_transitive(path_of(b, i), path_of(b, mid as int), key@);
                        }
                    }
                }
                lo = mid + 1;
            } else {
                proof {
                    assert forall|i: int| mid <= i < self.count implies seq_lt(
                        key@,
                        #[trigger] path_of(b, i),
                    ) by {
                        if i > mid {
                            assert(seq_lt(path_of(b, mid as int), path_of(b, i)));
                            lemma_lt_transitive(key@, path_of(b, mid as int), path_of(b, i));
                        }
                    }
                }
                hi = mid;
            }
        }
        proof {
            lemma_lt_irreflexive(key@);
            assert forall|i: int| 0 <= i < count(b) implies path_of(b, i) != key@ by {
                if i < lo {
                    assert(seq_lt(path_of(b, i), key@));
                } else {
                    assert(seq_lt(key@, path_of(b, i)));
                }
            }
        }
        None
    }

    /// The `i`-th entry (in path order).
    pub fn entry(&self, i: usize) -> (e: Entry<'a>)
        requires
            self.wf(),
            i < count(self.bytes()),
        ensures
            e.path@ == path_of(self.bytes(), i as int),
            e.headers@ == range_bytes(self.bytes(), i as int, R_HEADERS as int),
            e.identity@ == range_bytes(self.bytes(), i as int, R_IDENTITY as int),
            e.headers@.len() <= self.bytes().len(),
            e.identity@.len() <= self.bytes().len(),
            match e.gzip {
                Some(g) => range_len(self.bytes(), i as int, R_GZIP as int) > 0
                    && g@ == range_bytes(self.bytes(), i as int, R_GZIP as int)
                    && g@.len() <= self.bytes().len(),
                None => range_len(self.bytes(), i as int, R_GZIP as int) == 0,
            },
            match e.br {
                Some(g) => range_len(self.bytes(), i as int, R_BR as int) > 0
                    && g@ == range_bytes(self.bytes(), i as int, R_BR as int)
                    && g@.len() <= self.bytes().len(),
                None => range_len(self.bytes(), i as int, R_BR as int) == 0,
            },
    {
        let b = self.blob;
        assert(entry_ok(b@, i as int));
        assert(range_ok(b@, i as int, R_PATH as int));
        assert(range_ok(b@, i as int, R_HEADERS as int));
        assert(range_ok(b@, i as int, R_IDENTITY as int));
        assert(range_ok(b@, i as int, R_GZIP as int));
        assert(range_ok(b@, i as int, R_BR as int));
        let gzip = bytes_at(b, i, R_GZIP);
        let br = bytes_at(b, i, R_BR);
        Entry {
            path: bytes_at(b, i, R_PATH),
            headers: bytes_at(b, i, R_HEADERS),
            identity: bytes_at(b, i, R_IDENTITY),
            gzip: if gzip.is_empty() {
                None
            } else {
                Some(gzip)
            },
            br: if br.is_empty() {
                None
            } else {
                Some(br)
            },
        }
    }

    /// Return the raw byte slice for range `r` of entry `i`
    /// (empty slice when an optional compressed body `R_GZIP` / `R_BR` is absent).
    pub fn entry_range(&self, i: usize, r: usize) -> (out: &'a [u8])
        requires
            self.wf(),
            i < count(self.bytes()),
            r < NUM_RANGES,
        ensures
            out@ == range_bytes(self.bytes(), i as int, r as int),
            out@.len() <= self.bytes().len(),
    {
        assert(entry_ok(self.blob@, i as int));
        assert(range_ok(self.blob@, i as int, r as int));
        bytes_at(self.blob, i, r)
    }
}

} // verus!
#[cfg(all(test, feature = "alloc"))]
mod tests;
