//! Semantic digest and exact-representation hash algebra for `Store`.
//!
//! Inherits `#![forbid(unsafe_code)]` from the parent `store` module.
//!
//! Both `StorePin::body_digest` (over stored handles) and `digest_of_value`
//! (over owned `Value`s) fold domain tags and children through
//! `tlx_base::hash::FoldHasher` using the same canonical aliases
//! (`tlx_value::FcnKind` — intervals as sets of integers, `1..n` functions as
//! tuples, string-domain functions as records), so digests depend only on TLC
//! value equality and never on representation, handle numbers, or threads.

use tlx_base::hash::FoldHasher;
use tlx_value::{FcnKind, Sym, Value};

use super::{as_int, symbol, tag, Body, StoreError, StorePin, TAG_BOOL, TAG_INT, TAG_MODEL_VALUE, TAG_STR};

/// The value semantics of a stored function's keys: equal to a tuple (keys
/// `1..n`, also the empty function), to a record (string keys), or neither.
/// Re-exports `tlx_value::FcnKind` directly (`ARCH-02`, `CODE-08`).
pub(crate) use tlx_value::FcnKind as Alias;

/// `FcnKind::of` on the sorted keys of a stored function.
pub(crate) fn fcn_alias(keys: &[u64]) -> Alias {
    match (keys.first(), keys.last()) {
        (None, _) => Alias::Tuple,
        (Some(f), Some(l)) if as_int(*f) == Some(1) && as_int(*l) == Some(keys.len() as i64) => Alias::Tuple,
        (Some(f), _) if tag(*f) == TAG_STR => Alias::Record,
        _ => Alias::Fcn,
    }
}

const D_BOOL: u64 = 0x9c3a_5f1e_29d4_b701;
const D_INT: u64 = 0x2f6b_92c4_e85a_3d17;
const D_STR: u64 = 0x6d29_e7a1_43bc_f80b;
const D_MV: u64 = 0xb476_1d3e_9f02_c5b9;
const D_SET: u64 = 0x4e98_c06b_7d51_a24f;
const D_TUPLE: u64 = 0xe1c5_4a87_0e3f_96b3;
const D_RECORD: u64 = 0x7a0f_b39d_c218_e475;
const D_FCN: u64 = 0x025e_7c80_b46a_1d99;
const D_LARGE_INTERVAL: u64 = 0x5d14_8a73_c62e_f903;

/// Maximum interval (and equivalent contiguous integer set) cardinality hashed
/// element-by-element under `D_SET`. Larger intervals and contiguous integer
/// sets hash in O(1) via `(D_LARGE_INTERVAL, lo, hi)` so freezing large or
/// oversized 64-bit intervals (`0..2147483646`, `i64::MIN..i64::MAX`) neither
/// loops billions of times nor overflows signed 64-bit arithmetic while still
/// assigning identical digests to equal `Set` and `Interval` values.
const INTERVAL_DIGEST_INLINE_MAX: u128 = 4_096;

fn large_interval_digest(lo: i64, hi: i64) -> u64 {
    let mut d = FoldHasher::new();
    d.word(D_LARGE_INTERVAL);
    d.word(lo as u64);
    d.word(hi as u64);
    d.finish()
}

fn interval_digest(lo: i64, hi: i64) -> u64 {
    if hi < lo {
        return composite_start(D_SET, 0).finish();
    }
    let len = (hi as i128 - lo as i128 + 1) as u128;
    if len > INTERVAL_DIGEST_INLINE_MAX {
        return large_interval_digest(lo, hi);
    }
    let n = len as usize;
    let mut d = composite_start(D_SET, n);
    for i in 0..n as i64 {
        d.word(int_digest(lo + i));
    }
    d.finish()
}

fn int_digest(i: i64) -> u64 {
    let mut d = FoldHasher::new();
    d.word(D_INT);
    d.word(i as u64);
    d.finish()
}

fn bool_digest(b: bool) -> u64 {
    let mut d = FoldHasher::new();
    d.word(D_BOOL);
    d.word(b as u64);
    d.finish()
}

fn symbol_digest(tag: u64, s: &Sym) -> u64 {
    let mut d = FoldHasher::new();
    d.word(tag);
    d.word(s.text_hash());
    d.finish()
}

/// Start a composite digest: its kind tag and child count, followed by the
/// children's digests in order. `body_digest` (stored bodies) and
/// `value_digest` (owned values) share this layout so their results agree.
fn composite_start(tag: u64, n: usize) -> FoldHasher {
    let mut d = FoldHasher::new();
    d.word(tag);
    d.word(n as u64);
    d
}

/// The digest of an immediate handle.
pub(super) fn scalar_digest(h: u64) -> u64 {
    match tag(h) {
        TAG_INT => int_digest(as_int(h).expect("immediate integer handle")),
        TAG_BOOL => bool_digest(h >> super::TAG_BITS != 0),
        TAG_STR => symbol_digest(D_STR, &symbol(h).expect("invalid symbol handle")),
        TAG_MODEL_VALUE => symbol_digest(D_MV, &symbol(h).expect("invalid symbol handle")),
        _ => unreachable!("not an immediate handle"),
    }
}

/// The hash of a body's exact representation (its kind, witness and child
/// handles).
pub(super) fn exact_hash(body: &Body) -> u64 {
    let mut d = FoldHasher::new();
    d.word(body.kind_tag());
    match body {
        Body::Int(i) => d.word(*i as u64),
        Body::Interval(lo, hi) => {
            d.word(*lo as u64);
            d.word(*hi as u64);
        }
        Body::Set(es) | Body::Tuple(es) | Body::Fcn(es, _) => {
            d.word(es.len() as u64);
            es.iter().for_each(|e| d.word(*e));
        }
        Body::Record(fs) => {
            d.word(fs.len() as u64);
            for (k, e) in fs.iter() {
                d.word(k.id() as u64);
                d.word(*e);
            }
        }
    }
    let h = d.finish();
    #[cfg(test)]
    let h = super::tests::tiny_hash(h);
    h
}

impl StorePin<'_> {
    fn int_value(&self, h: u64) -> Option<i64> {
        if let Some(i) = as_int(h) {
            return Some(i);
        }
        match self.node(h).map(|n| &n.body) {
            Some(Body::Int(i)) => Some(*i),
            _ => None,
        }
    }

    /// The semantic digest of a body (see `digest_of_value` for the algebra;
    /// both must agree).
    pub(super) fn body_digest(&self, body: &Body) -> u64 {
        match body {
            Body::Int(i) => int_digest(*i),
            Body::Set(es) => {
                if es.len() as u128 > INTERVAL_DIGEST_INLINE_MAX {
                    if let (Some(lo), Some(hi)) = (self.int_value(es[0]), self.int_value(es[es.len() - 1])) {
                        if (hi as i128) - (lo as i128) + 1 == es.len() as i128 {
                            return large_interval_digest(lo, hi);
                        }
                    }
                }
                let mut d = composite_start(D_SET, es.len());
                es.iter().for_each(|e| d.word(self.digest(*e)));
                d.finish()
            }
            Body::Interval(lo, hi) => interval_digest(*lo, *hi),
            Body::Tuple(es) => {
                let mut d = composite_start(D_TUPLE, es.len());
                es.iter().for_each(|e| d.word(self.digest(*e)));
                d.finish()
            }
            Body::Record(fs) => {
                let mut d = composite_start(D_RECORD, fs.len());
                for (k, e) in fs.iter() {
                    d.word(k.text_hash());
                    d.word(self.digest(*e));
                }
                d.finish()
            }
            Body::Fcn(kv, _) => {
                let n = kv.len() / 2;
                let (keys, vals) = kv.split_at(n);
                match fcn_alias(keys) {
                    Alias::Tuple => {
                        let mut d = composite_start(D_TUPLE, n);
                        vals.iter().for_each(|e| d.word(self.digest(*e)));
                        d.finish()
                    }
                    Alias::Record => {
                        let mut d = composite_start(D_RECORD, n);
                        for (k, e) in keys.iter().zip(vals) {
                            let s = symbol(*k).expect("invalid string key");
                            d.word(s.text_hash());
                            d.word(self.digest(*e));
                        }
                        d.finish()
                    }
                    Alias::Fcn => {
                        let mut d = composite_start(D_FCN, n);
                        for (k, e) in keys.iter().zip(vals) {
                            d.word(self.digest(*k));
                            d.word(self.digest(*e));
                        }
                        d.finish()
                    }
                }
            }
        }
    }
}

/// The semantic digest of a value outside any store, computed directly from
/// the owned value: the result equals `Store::digest(s.freeze(v)?)` for any
/// store `s` without creating one. The compiled tier fingerprints VIEW values
/// and permuted `Ref` values that do not fit the store with this; the store
/// tests use it as an independent digest oracle.
pub fn digest_of_value(v: &Value) -> Result<u64, StoreError> {
    value_digest(v)
}

/// `body_digest` over an owned value, with the same tags, child order and
/// aliases (an interval is a set of its integers; an enumerated function with
/// keys `1..n` is a tuple and with string keys a record). Lazy values are
/// normalized first, as `Store::freeze` does.
fn value_digest(v: &Value) -> Result<u64, StoreError> {
    Ok(match v {
        Value::Int(i) => int_digest(*i),
        Value::Bool(b) => bool_digest(*b),
        Value::Str(s) => symbol_digest(D_STR, s),
        Value::ModelValue(s) => symbol_digest(D_MV, s),
        Value::Set(es) => {
            if es.len() as u128 > INTERVAL_DIGEST_INLINE_MAX {
                if let (Value::Int(lo), Value::Int(hi)) = (&es[0], &es[es.len() - 1]) {
                    if (*hi as i128) - (*lo as i128) + 1 == es.len() as i128 {
                        return Ok(large_interval_digest(*lo, *hi));
                    }
                }
            }
            let mut d = composite_start(D_SET, es.len());
            for e in es.iter() {
                d.word(value_digest(e)?);
            }
            d.finish()
        }
        Value::Interval(lo, hi) => interval_digest(*lo, *hi),
        Value::Tuple(es) => {
            let mut d = composite_start(D_TUPLE, es.len());
            for e in es.iter() {
                d.word(value_digest(e)?);
            }
            d.finish()
        }
        Value::Record(fs) => {
            let mut d = composite_start(D_RECORD, fs.len());
            for (k, e) in fs.iter() {
                d.word(k.text_hash());
                d.word(value_digest(e)?);
            }
            d.finish()
        }
        Value::Fcn(ps, _) => {
            let n = ps.len();
            match FcnKind::of(ps) {
                FcnKind::Tuple => {
                    let mut d = composite_start(D_TUPLE, n);
                    for (_, x) in ps.iter() {
                        d.word(value_digest(x)?);
                    }
                    d.finish()
                }
                FcnKind::Record => {
                    let mut d = composite_start(D_RECORD, n);
                    for (k, x) in ps.iter() {
                        let Value::Str(s) = k else { unreachable!("record keys are strings") };
                        d.word(s.text_hash());
                        d.word(value_digest(x)?);
                    }
                    d.finish()
                }
                FcnKind::Fcn => {
                    let mut d = composite_start(D_FCN, n);
                    for (k, x) in ps.iter() {
                        d.word(value_digest(k)?);
                        d.word(value_digest(x)?);
                    }
                    d.finish()
                }
            }
        }
        Value::LazySet(_) | Value::LazyFcn(_) => {
            let n = v.normalize().map_err(|e| StoreError::NotFinite(e.to_string()))?;
            if !n.is_normal() {
                return Err(StoreError::NotFinite(format!("{v}")));
            }
            value_digest(&n)?
        }
    })
}
