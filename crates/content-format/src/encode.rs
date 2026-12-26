//! Host-side encoder (unverified). Output is re-validated by the verified
//! [`crate::Content::parse`] in tests and at kernel boot.

use alloc::vec::Vec;

use crate::{ENTRY_LEN, HEADER_LEN, MAGIC, VERSION};

/// One response to encode.
#[derive(Clone, Debug)]
pub struct EncodeEntry<'a> {
    pub path: &'a [u8],
    pub headers: &'a [u8],
    pub identity: &'a [u8],
    pub gzip: Option<&'a [u8]>,
    pub br: Option<&'a [u8]>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum EncodeError {
    /// Path is empty or does not start with '/'.
    BadPath(Vec<u8>),
    /// Two entries share a path.
    Duplicate(Vec<u8>),
    /// A compressed variant was supplied but is empty.
    EmptyCompressed(Vec<u8>),
    /// The blob would exceed `u32::MAX` bytes.
    TooLarge,
}

/// Encode `entries` (any order) into a content blob.
pub fn encode(entries: &[EncodeEntry<'_>]) -> Result<Vec<u8>, EncodeError> {
    let mut sorted: Vec<&EncodeEntry<'_>> = entries.iter().collect();
    sorted.sort_by(|a, b| a.path.cmp(b.path));
    for w in sorted.windows(2) {
        if w[0].path == w[1].path {
            return Err(EncodeError::Duplicate(w[0].path.to_vec()));
        }
    }
    for e in &sorted {
        if e.path.first() != Some(&b'/') {
            return Err(EncodeError::BadPath(e.path.to_vec()));
        }
        if e.gzip.is_some_and(<[u8]>::is_empty) || e.br.is_some_and(<[u8]>::is_empty) {
            return Err(EncodeError::EmptyCompressed(e.path.to_vec()));
        }
    }

    let table_end = HEADER_LEN + ENTRY_LEN * sorted.len();
    let mut table = Vec::with_capacity(ENTRY_LEN * sorted.len());
    let mut data: Vec<u8> = Vec::new();
    let mut push = |table: &mut Vec<u8>, bytes: &[u8]| -> Result<(), EncodeError> {
        let off = u32::try_from(table_end + data.len()).map_err(|_| EncodeError::TooLarge)?;
        let len = u32::try_from(bytes.len()).map_err(|_| EncodeError::TooLarge)?;
        table.extend_from_slice(&off.to_le_bytes());
        table.extend_from_slice(&len.to_le_bytes());
        data.extend_from_slice(bytes);
        Ok(())
    };
    for e in &sorted {
        push(&mut table, e.path)?;
        push(&mut table, e.headers)?;
        push(&mut table, e.identity)?;
        push(&mut table, e.gzip.unwrap_or(&[]))?;
        push(&mut table, e.br.unwrap_or(&[]))?;
    }

    let count = u32::try_from(sorted.len()).map_err(|_| EncodeError::TooLarge)?;
    let mut out = Vec::with_capacity(table_end + data.len());
    out.extend_from_slice(&MAGIC.to_le_bytes());
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&table);
    out.extend_from_slice(&data);
    u32::try_from(out.len()).map_err(|_| EncodeError::TooLarge)?;
    Ok(out)
}
