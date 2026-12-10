//! Record formats of encoded blocks (docs/scale.md §5.1).
//!
//! A record is a queued state: its trace-log reference, its fingerprint and
//! either its word encoding (`StateCodec`, `W` words) or its byte-serialized
//! payload (`Persist`). Three block kinds:
//!
//! - raw: fixed-size records `log | fp | W words` (8-byte little-endian
//!   words), so that a record can be found by its index;
//! - XOR-varint: `varint(zigzag(log - previous log)) | fp (8 bytes) |
//!   bitmap of the words that differ from the previous record's (⌈W/8⌉
//!   bytes) | varint(word XOR previous word) for each of them`. The first
//!   record of a block is relative to zeros, so a block decodes on its own;
//! - bytes: self-contained variable-length records
//!   `uvar(log) | fp (8 bytes LE) | uvar(payload.len()) | payload`.

use tlx_base::bytes::{get_uvar, get_uvar_trusted as get_varint, put_uvar as put_varint, put_uvar_at as put_varint_at, unzigzag, zigzag};

/// Bytes of a raw record of `w` words.
#[inline]
pub(crate) fn raw_size(w: usize) -> usize {
    16 + 8 * w
}

/// The largest XOR-varint record of `w` words.
pub(crate) fn xor_max_size(w: usize) -> usize {
    10 + 8 + w.div_ceil(8) + 10 * w
}

/// Append a raw record.
#[inline]
pub(crate) fn put_raw(out: &mut Vec<u8>, log: u64, fp: u64, words: &[u64]) {
    out.reserve(raw_size(words.len()));
    out.extend_from_slice(&log.to_le_bytes());
    out.extend_from_slice(&fp.to_le_bytes());
    if cfg!(target_endian = "little") {
        // SAFETY: any initialized `u64`s are valid bytes.
        out.extend_from_slice(unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), 8 * words.len()) });
    } else {
        for w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
    }
}

#[inline]
fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

/// Read the raw record `rec` (its bytes): `(log, fp)`, the words in `words`.
#[inline]
pub(crate) fn get_raw(rec: &[u8], words: &mut [u64]) -> (u64, u64) {
    let body = &rec[16..16 + 8 * words.len()];
    if cfg!(target_endian = "little") {
        // SAFETY: `body` has exactly the bytes of `words`, any bytes are a
        // valid `u64`, and the two do not overlap.
        unsafe { std::ptr::copy_nonoverlapping(body.as_ptr(), words.as_mut_ptr().cast::<u8>(), body.len()) };
    } else {
        for (i, w) in words.iter_mut().enumerate() {
            *w = u64_at(body, 8 * i);
        }
    }
    (u64_at(rec, 0), u64_at(rec, 8))
}

/// The previous record of an XOR-varint block (zeros before the first).
#[derive(Clone)]
pub(crate) struct XorPrev {
    pub(crate) log: u64,
    pub(crate) words: Vec<u64>,
}

impl XorPrev {
    pub(crate) fn new(w: usize) -> XorPrev {
        XorPrev { log: 0, words: vec![0; w] }
    }

    /// Start a block.
    pub(crate) fn reset(&mut self) {
        self.log = 0;
        self.words.fill(0);
    }
}

/// Append an XOR-varint record relative to `prev`, which becomes this record.
pub(crate) fn put_xor(out: &mut Vec<u8>, prev: &mut XorPrev, log: u64, fp: u64, words: &[u64]) {
    debug_assert_eq!(words.len(), prev.words.len());
    // (Written into the reserved spare capacity: no capacity check per byte.)
    let n = words.len();
    out.reserve(xor_max_size(n));
    let len = out.len();
    let buf = &mut out.spare_capacity_mut()[..xor_max_size(n)];
    let mut at = put_varint_at(buf, 0, zigzag(log.wrapping_sub(prev.log) as i64));
    prev.log = log;
    for (k, b) in fp.to_le_bytes().into_iter().enumerate() {
        buf[at + k].write(b);
    }
    at += 8;
    let bitmap = at;
    at += n.div_ceil(8);
    for (g, (ws, ps)) in words.chunks(8).zip(prev.words.chunks_mut(8)).enumerate() {
        // The changed words of the group (without a branch per word: most
        // are unchanged), then their XOR values.
        let mut bits = 0u8;
        for (i, (w, p)) in ws.iter().zip(ps.iter()).enumerate() {
            bits |= ((w != p) as u8) << i;
        }
        buf[bitmap + g].write(bits);
        while bits != 0 {
            let i = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            at = put_varint_at(buf, at, ws[i] ^ ps[i]);
            ps[i] = ws[i];
        }
    }
    // SAFETY: the first `at` bytes of the spare capacity were written.
    unsafe { out.set_len(len + at) };
}

/// Read the XOR-varint record at `*pos` of `b` relative to `prev` (which
/// becomes it); returns its fingerprint (the log is `prev.log`, the words
/// `prev.words`).
pub(crate) fn get_xor(b: &[u8], pos: &mut usize, prev: &mut XorPrev) -> u64 {
    prev.log = prev.log.wrapping_add(unzigzag(get_varint(b, pos)) as u64);
    let fp = u64_at(b, *pos);
    *pos += 8;
    let w = prev.words.len();
    let bitmap = *pos;
    *pos += w.div_ceil(8);
    for byte in 0..w.div_ceil(8) {
        let mut bits = b[bitmap + byte];
        while bits != 0 {
            let i = byte * 8 + bits.trailing_zeros() as usize;
            bits &= bits - 1;
            prev.words[i] ^= get_varint(b, pos);
        }
    }
    fp
}

/// Byte length of an unsigned varint encoding `value`.
#[inline]
fn uvar_len(mut value: u64) -> usize {
    let mut n = 1;
    while value >= 0x80 {
        value >>= 7;
        n += 1;
    }
    n
}

/// Encoded byte length of a `Kind::Bytes` record with `log` and a payload of
/// `payload_len` bytes, or `None` if it would exceed `u32::MAX` bytes (the
/// segment offset width of `Block::Encoded`).
#[inline]
pub(crate) fn bytes_record_len(log: u64, payload_len: usize) -> Option<usize> {
    let plen = u32::try_from(payload_len).ok()?;
    let total = uvar_len(log).checked_add(8)?.checked_add(uvar_len(u64::from(plen)))?.checked_add(payload_len)?;
    u32::try_from(total).ok()?;
    Some(total)
}

/// Append a framed `Kind::Bytes` record:
/// `uvar(log) | fp (8 B LE) | uvar(payload.len()) | payload`.
pub(crate) fn put_bytes(out: &mut Vec<u8>, log: u64, fp: u64, payload: &[u8]) {
    put_varint(out, log);
    out.extend_from_slice(&fp.to_le_bytes());
    put_varint(out, payload.len() as u64);
    out.extend_from_slice(payload);
}

/// Read a framed `Kind::Bytes` record at `*pos` within `b[..end]`.
/// Returns `(log, fp, payload)` and advances `*pos`, or an error if the
/// framing is truncated or malformed.
pub(crate) fn get_bytes<'a>(b: &'a [u8], pos: &mut usize, end: usize) -> Result<(u64, u64, &'a [u8]), String> {
    let slice = b.get(..end).ok_or_else(|| "corrupt byte queue block: segment truncated".to_string())?;
    let log = get_uvar(slice, pos).map_err(|_| "corrupt byte queue block: truncated log varint".to_string())?;
    let fp_end = pos.checked_add(8).filter(|&e| e <= end).ok_or_else(|| "corrupt byte queue block: truncated fingerprint".to_string())?;
    let fp = u64_at(slice, *pos);
    *pos = fp_end;
    let len = get_uvar(slice, pos).map_err(|_| "corrupt byte queue block: truncated length varint".to_string())?;
    let len = usize::try_from(len).map_err(|_| "corrupt byte queue block: payload length overflow".to_string())?;
    let payload_end =
        pos.checked_add(len).filter(|&e| e <= end).ok_or_else(|| "corrupt byte queue block: truncated payload".to_string())?;
    let payload = &slice[*pos..payload_end];
    *pos = payload_end;
    Ok((log, fp, payload))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A deterministic pseudo-random generator (xorshift).
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    /// Records like a frontier's: siblings differing in a few small words,
    /// sometimes in extreme ones.
    fn records(rng: &mut Rng, w: usize, n: usize) -> Vec<(u64, u64, Vec<u64>)> {
        let mut cur = vec![0u64; w];
        let mut log = (rng.next() % 4) << 48;
        (0..n)
            .map(|_| {
                for _ in 0..rng.next() % 4 {
                    if w > 0 {
                        let i = (rng.next() % w as u64) as usize;
                        cur[i] = match rng.next() % 4 {
                            0 => u64::MAX,
                            1 => rng.next(),
                            _ => rng.next() % 16,
                        };
                    }
                }
                // Mostly increasing logs, sometimes not.
                log = if rng.next().is_multiple_of(8) { rng.next() } else { log.wrapping_add(rng.next() % 5) };
                (log, rng.next(), cur.clone())
            })
            .collect()
    }

    #[test]
    fn varint_round_trip() {
        let mut rng = Rng(7);
        let mut vals = vec![0, 1, 127, 128, 255, 16383, 16384, u64::MAX, u64::MAX - 1, 1 << 63];
        vals.extend((0..1000).map(|_| rng.next() >> (rng.next() % 64)));
        let mut b = Vec::new();
        for &v in &vals {
            put_varint(&mut b, v);
        }
        let mut pos = 0;
        for &v in &vals {
            assert_eq!(get_varint(&b, &mut pos), v);
        }
        assert_eq!(pos, b.len());
        for d in [0i64, 1, -1, i64::MAX, i64::MIN, 12345, -12345] {
            assert_eq!(unzigzag(zigzag(d)), d);
        }
    }

    #[test]
    fn xor_round_trip() {
        let mut rng = Rng(0x1234_5678);
        for w in [0, 1, 7, 8, 9, 17, 64, 287] {
            let recs = records(&mut rng, w, 300);
            let mut b = Vec::new();
            let mut prev = XorPrev::new(w);
            for (log, fp, words) in &recs {
                let before = b.len();
                put_xor(&mut b, &mut prev, *log, *fp, words);
                assert!(b.len() - before <= xor_max_size(w));
            }
            let mut prev = XorPrev::new(w);
            let mut pos = 0;
            for (log, fp, words) in &recs {
                assert_eq!(get_xor(&b, &mut pos, &mut prev), *fp);
                assert_eq!(prev.log, *log);
                assert_eq!(&prev.words, words);
            }
            assert_eq!(pos, b.len());
        }
    }

    #[test]
    fn raw_round_trip() {
        let mut rng = Rng(99);
        let recs = records(&mut rng, 13, 50);
        let mut b = Vec::new();
        for (log, fp, words) in &recs {
            put_raw(&mut b, *log, *fp, words);
        }
        assert_eq!(b.len(), recs.len() * raw_size(13));
        let mut words = vec![0; 13];
        for (k, (log, fp, want)) in recs.iter().enumerate().rev() {
            let at = k * raw_size(13);
            assert_eq!(get_raw(&b[at..at + raw_size(13)], &mut words), (*log, *fp));
            assert_eq!(&words, want);
        }
    }

    #[test]
    fn xor_worst_case_size() {
        let w = 9;
        let mut b = Vec::new();
        let mut prev = XorPrev::new(w);
        put_xor(&mut b, &mut prev, 1 << 63, u64::MAX, &[u64::MAX; 9]);
        // (A log delta whose zigzag needs all 64 bits.)
        put_xor(&mut b, &mut prev, 0, 0, &[0; 9]);
        let first = b.len();
        assert!(first <= 2 * xor_max_size(w));
        let mut prev = XorPrev::new(w);
        let mut pos = 0;
        assert_eq!(get_xor(&b, &mut pos, &mut prev), u64::MAX);
        assert_eq!((prev.log, prev.words.clone()), (1 << 63, vec![u64::MAX; 9]));
        assert_eq!(get_xor(&b, &mut pos, &mut prev), 0);
        assert_eq!((prev.log, prev.words.clone()), (0, vec![0; 9]));
    }

    #[test]
    fn bytes_round_trip_and_corrupt_inputs() {
        let records: Vec<(u64, u64, Vec<u8>)> = vec![
            (0, 0, vec![]),
            (1, 0xDEAD_BEEF_CAFE_BABE, vec![42]),
            (127, 1, vec![1, 2, 3, 4]),
            (128, u64::MAX, vec![0xAA; 300]),
            (u64::MAX, 0x1234_5678_9ABC_DEF0, (0..255u8).collect()),
        ];
        let mut buf = Vec::new();
        for (log, fp, payload) in &records {
            let before = buf.len();
            let expected_len = bytes_record_len(*log, payload.len()).expect("fits in u32");
            put_bytes(&mut buf, *log, *fp, payload);
            assert_eq!(buf.len() - before, expected_len);
        }
        let mut pos = 0;
        let end = buf.len();
        for (log, fp, payload) in &records {
            let (got_log, got_fp, got_payload) = get_bytes(&buf, &mut pos, end).expect("valid record");
            assert_eq!((got_log, got_fp, got_payload), (*log, *fp, payload.as_slice()));
        }
        assert_eq!(pos, end);

        // Overflowing u32 segment offset limit returns None.
        assert!(bytes_record_len(0, u32::MAX as usize).is_none());
        assert!(bytes_record_len(u64::MAX, (u32::MAX as usize) - 10).is_none());

        // Truncated or malformed framing returns Err without panicking.
        assert!(get_bytes(&buf, &mut 0, buf.len() + 1).is_err());
        assert!(get_bytes(&[], &mut 0, 0).is_err());
        let mut p = 0;
        assert!(get_bytes(&buf, &mut p, 4).is_err());
        let mut bad_len = Vec::new();
        put_bytes(&mut bad_len, 7, 99, &[1, 2, 3, 4]);
        let truncated_end = bad_len.len() - 1;
        let mut p = 0;
        assert!(get_bytes(&bad_len, &mut p, truncated_end).is_err());
    }
}
