//! Zero-allocation encoded-word and `ValueStore`-handle evaluation of
//! [`tlx_value::ProgressQuery`] directly over [`LayoutNode`] (`ARCH-02`).

use tlx_value::{eval_value_progress, ProgressQuery, Sym, Value};

use super::{Kind, LayoutNode, MapLayout};
use crate::dynval;
use crate::layout::FieldLoc;
use crate::store::{as_int, tag, Body, StorePin, TAG_STR};

const CAP: u64 = u32::MAX as u64;

#[inline]
fn peel_map_query(query: ProgressQuery<'_>) -> Option<ProgressQuery<'_>> {
    match query {
        ProgressQuery::MapIntSum(d) if d >= 1 => Some(ProgressQuery::MapIntSum(d - 1)),
        ProgressQuery::MapRecordFieldIntSum(field, d) if d >= 1 => Some(ProgressQuery::MapRecordFieldIntSum(field, d - 1)),
        ProgressQuery::SetCard(d) if d >= 1 => Some(ProgressQuery::SetCard(d - 1)),
        _ => None,
    }
}

impl LayoutNode {
    /// Evaluate `query` directly on `words` encoded under `self` without
    /// decoding unrelated fields or cloning full states.
    pub fn eval_progress(&self, words: &[u64], query: ProgressQuery<'_>) -> Result<u64, String> {
        let query = match query {
            ProgressQuery::MapIntSum(0) => ProgressQuery::ScalarInt,
            ProgressQuery::MapRecordFieldIntSum(field, 0) => ProgressQuery::RecordFieldInt(field),
            other => other,
        };
        match &self.kind {
            Kind::Int { lo, .. } => eval_int_progress(*lo, words[0], query),
            Kind::Atom(u) => {
                let idx = words[0] as usize;
                let v = u.get(idx).ok_or_else(|| format!("sweep-line progress atom index {idx} out of bounds"))?;
                eval_value_progress(v, query)
            }
            Kind::Set { bitset, .. } => eval_set_progress(*bitset, words, query),
            Kind::Fcn { dom, range, slot, key_variants, .. } => eval_fcn_progress(dom, range, slot, key_variants, words, query),
            Kind::Map { range, layout: MapLayout::Dense { dims, .. }, .. } => eval_dense_map_progress(self, words, dims, range, query),
            Kind::Map { range, layout: MapLayout::Sorted { dims }, .. } => eval_sorted_map_progress(self, words, dims, range, query),
            Kind::Record { fields, .. } => eval_record_progress(fields, words, query),
            Kind::Tuple { elems, .. } => eval_tuple_progress(elems, words, query),
            Kind::Seq { elem, slot, .. } => eval_seq_progress(elem, slot, words, query),
            Kind::Union { arms, .. } => {
                let arm = words[0] as usize;
                let node = arms.get(arm).ok_or_else(|| format!("sweep-line progress union arm {arm} out of bounds"))?;
                node.eval_progress(&words[1..], query)
            }
            Kind::Ref(store) => {
                let pin = store.pin();
                eval_store_progress(&pin, words[0], query)
            }
            Kind::Dyn => {
                let v = dynval::lookup(words[0]);
                eval_value_progress(&v, query)
            }
            Kind::Never | Kind::Bool => Err("sweep-line progress query on non-numeric Never/Bool slot".into()),
        }
    }
}

fn eval_int_progress(lo: i64, word: u64, query: ProgressQuery<'_>) -> Result<u64, String> {
    match query {
        ProgressQuery::ScalarInt => {
            let val = (lo as i128) + (word as i128);
            if val < 0 {
                return Err(format!("sweep-line progress expected non-negative integer, got {val}"));
            }
            Ok(val.min(i128::from(CAP)) as u64)
        }
        _ => Err("sweep-line progress query mismatch on Int slot".into()),
    }
}

fn eval_set_progress(bitset: Option<u64>, words: &[u64], query: ProgressQuery<'_>) -> Result<u64, String> {
    match query {
        ProgressQuery::SetCard(0) => {
            let card = match bitset {
                Some(n) => {
                    let nwords = (n as usize).div_ceil(64);
                    words[..nwords].iter().fold(0u64, |acc, &w| acc.saturating_add(u64::from(w.count_ones())))
                }
                None => words[0],
            };
            Ok(card.min(CAP))
        }
        _ => Err("sweep-line progress query mismatch on Set slot".into()),
    }
}

fn eval_fcn_progress(
    dom: &[Value],
    range: &LayoutNode,
    slot: &crate::layout::SlotLayout,
    key_variants: &[(usize, std::sync::Arc<[Value]>)],
    words: &[u64],
    query: ProgressQuery<'_>,
) -> Result<u64, String> {
    if let Some(inner) = peel_map_query(query) {
        let mut acc = 0u64;
        for i in 0..dom.len() {
            acc = acc.saturating_add(eval_at_loc(range, words, slot.loc(0, i), inner)?).min(CAP);
        }
        return Ok(acc);
    }
    match query {
        ProgressQuery::FuncDomCard => Ok((dom.len() as u64).min(CAP)),
        ProgressQuery::MapKeyInt(key) => {
            let pos = find_fcn_key(dom, key_variants, key).ok_or_else(|| format!("sweep-line progress key {key} outside Fcn domain"))?;
            eval_at_loc(range, words, slot.loc(0, pos), ProgressQuery::ScalarInt)
        }
        ProgressQuery::RecordFieldInt(field) => {
            let key = Value::Str(field);
            let pos =
                find_fcn_key(dom, key_variants, &key).ok_or_else(|| format!("sweep-line progress missing field {}", field.as_str()))?;
            eval_at_loc(range, words, slot.loc(0, pos), ProgressQuery::ScalarInt)
        }
        _ => Err("sweep-line progress query mismatch on Fcn slot".into()),
    }
}

pub(super) fn find_fcn_key(dom: &[Value], key_variants: &[(usize, std::sync::Arc<[Value]>)], key: &Value) -> Option<usize> {
    dom.iter().position(|k| k == key).or_else(|| key_variants.iter().find_map(|(p, vs)| vs.iter().any(|v| v == key).then_some(*p)))
}

fn eval_dense_map_progress(
    node: &LayoutNode,
    words: &[u64],
    dims: &crate::layout::MapDims,
    range: &LayoutNode,
    query: ProgressQuery<'_>,
) -> Result<u64, String> {
    if let Some(inner) = peel_map_query(query) {
        return eval_dense_map_sum(words, dims, range, inner);
    }
    match query {
        ProgressQuery::FuncDomCard => {
            let card = words[..dims.bitset_words].iter().fold(0u64, |acc, &w| acc.saturating_add(u64::from(w.count_ones())));
            Ok(card.min(CAP))
        }
        ProgressQuery::MapKeyInt(_) | ProgressQuery::RecordFieldInt(_) => eval_value_progress(&node.decode(words), query),
        _ => Err("sweep-line progress query mismatch on dense Map slot".into()),
    }
}

fn eval_sorted_map_progress(
    node: &LayoutNode,
    words: &[u64],
    dims: &crate::layout::SortedMapDims,
    range: &LayoutNode,
    query: ProgressQuery<'_>,
) -> Result<u64, String> {
    if let Some(inner) = peel_map_query(query) {
        return eval_sorted_map_sum(words, dims, range, inner);
    }
    match query {
        ProgressQuery::FuncDomCard => Ok(words[0].min(CAP)),
        ProgressQuery::MapKeyInt(_) | ProgressQuery::RecordFieldInt(_) => eval_value_progress(&node.decode(words), query),
        _ => Err("sweep-line progress query mismatch on sorted Map slot".into()),
    }
}

fn eval_record_progress(fields: &[(Sym, LayoutNode, FieldLoc)], words: &[u64], query: ProgressQuery<'_>) -> Result<u64, String> {
    if let Some(inner) = peel_map_query(query) {
        let mut acc = 0u64;
        for (_, fnode, floc) in fields {
            acc = acc.saturating_add(eval_at_loc(fnode, words, *floc, inner)?).min(CAP);
        }
        return Ok(acc);
    }
    match query {
        ProgressQuery::FuncDomCard => Ok((fields.len() as u64).min(CAP)),
        ProgressQuery::RecordFieldInt(sym) => {
            let (_, fnode, floc) = fields
                .iter()
                .find(|(k, _, _)| *k == sym)
                .ok_or_else(|| format!("sweep-line progress missing record field {}", sym.as_str()))?;
            eval_at_loc(fnode, words, *floc, ProgressQuery::ScalarInt)
        }
        ProgressQuery::MapKeyInt(Value::Str(sym)) => {
            let (_, fnode, floc) = fields
                .iter()
                .find(|(k, _, _)| *k == *sym)
                .ok_or_else(|| format!("sweep-line progress missing record key {}", sym.as_str()))?;
            eval_at_loc(fnode, words, *floc, ProgressQuery::ScalarInt)
        }
        _ => Err("sweep-line progress query mismatch on Record slot".into()),
    }
}

fn eval_tuple_progress(elems: &[(LayoutNode, FieldLoc)], words: &[u64], query: ProgressQuery<'_>) -> Result<u64, String> {
    if let Some(inner) = peel_map_query(query) {
        let mut acc = 0u64;
        for (enode, eloc) in elems {
            acc = acc.saturating_add(eval_at_loc(enode, words, *eloc, inner)?).min(CAP);
        }
        return Ok(acc);
    }
    match query {
        ProgressQuery::FuncDomCard => Ok((elems.len() as u64).min(CAP)),
        ProgressQuery::MapKeyInt(Value::Int(k)) if *k >= 1 && (*k as usize) <= elems.len() => {
            let (enode, eloc) = &elems[*k as usize - 1];
            eval_at_loc(enode, words, *eloc, ProgressQuery::ScalarInt)
        }
        _ => Err("sweep-line progress query mismatch on Tuple slot".into()),
    }
}

fn eval_seq_progress(elem: &LayoutNode, slot: &crate::layout::SlotLayout, words: &[u64], query: ProgressQuery<'_>) -> Result<u64, String> {
    let len = words[0] as usize;
    if let Some(inner) = peel_map_query(query) {
        let mut acc = 0u64;
        for i in 0..len {
            acc = acc.saturating_add(eval_at_loc(elem, words, slot.loc(1, i), inner)?).min(CAP);
        }
        return Ok(acc);
    }
    match query {
        ProgressQuery::FuncDomCard => Ok((len as u64).min(CAP)),
        ProgressQuery::MapKeyInt(Value::Int(k)) if *k >= 1 && (*k as usize) <= len => {
            eval_at_loc(elem, words, slot.loc(1, *k as usize - 1), ProgressQuery::ScalarInt)
        }
        _ => Err("sweep-line progress query mismatch on Seq slot".into()),
    }
}

#[inline]
fn eval_at_loc(node: &LayoutNode, words: &[u64], loc: FieldLoc, query: ProgressQuery<'_>) -> Result<u64, String> {
    match loc {
        FieldLoc::Words(o) => node.eval_progress(&words[o..], query),
        FieldLoc::Bits(pos) => {
            let tmp = [pos.extract(words)];
            node.eval_progress(&tmp, query)
        }
    }
}

fn eval_dense_map_sum(words: &[u64], dims: &crate::layout::MapDims, range: &LayoutNode, inner: ProgressQuery<'_>) -> Result<u64, String> {
    let mut acc = 0u64;
    for (wi, &word) in words[..dims.bitset_words].iter().enumerate() {
        let mut bits = word;
        while bits != 0 {
            let bit = bits.trailing_zeros() as usize;
            let rank = wi * 64 + bit;
            acc = acc.saturating_add(eval_at_loc(range, words, dims.slot_loc(rank), inner)?).min(CAP);
            bits &= bits - 1;
        }
    }
    Ok(acc)
}

fn eval_sorted_map_sum(
    words: &[u64],
    dims: &crate::layout::SortedMapDims,
    range: &LayoutNode,
    inner: ProgressQuery<'_>,
) -> Result<u64, String> {
    let len = words[0] as usize;
    let mut acc = 0u64;
    for i in 0..len {
        let off = dims.val_offset(i);
        acc = acc.saturating_add(range.eval_progress(&words[off..], inner)?).min(CAP);
    }
    Ok(acc)
}

fn eval_store_progress(pin: &StorePin<'_>, h: u64, query: ProgressQuery<'_>) -> Result<u64, String> {
    match query {
        ProgressQuery::ScalarInt => {
            if let Some(n) = as_int(h) {
                if n < 0 {
                    return Err(format!("sweep-line progress expected non-negative integer, got {n}"));
                }
                return Ok((n as u64).min(CAP));
            }
            if let Some(node) = pin.node(h) {
                if let Body::Int(n) = node.body {
                    if n < 0 {
                        return Err(format!("sweep-line progress expected non-negative integer, got {n}"));
                    }
                    return Ok((n as u64).min(CAP));
                }
            }
            Err("sweep-line progress expected stored integer".into())
        }
        ProgressQuery::RecordFieldInt(sym) => {
            let fval = pin.field(h, sym).map_err(|_| format!("sweep-line progress missing stored field {}", sym.as_str()))?;
            eval_store_progress(pin, fval, ProgressQuery::ScalarInt)
        }
        ProgressQuery::MapKeyInt(_) => eval_value_progress(&pin.thaw(h), query),
        ProgressQuery::MapIntSum(0) => eval_store_progress(pin, h, ProgressQuery::ScalarInt),
        ProgressQuery::MapIntSum(d) => sum_store_values(pin, h, ProgressQuery::MapIntSum(d - 1)),
        ProgressQuery::MapRecordFieldIntSum(sym, 0) => eval_store_progress(pin, h, ProgressQuery::RecordFieldInt(sym)),
        ProgressQuery::MapRecordFieldIntSum(sym, d) => sum_store_values(pin, h, ProgressQuery::MapRecordFieldIntSum(sym, d - 1)),
        ProgressQuery::SetCard(0) => {
            let Some(node) = pin.node(h) else {
                return Err("sweep-line progress expected stored set".into());
            };
            match &node.body {
                Body::Set(es) => Ok((es.len() as u64).min(CAP)),
                Body::Interval(lo, hi) => {
                    let len = if hi < lo { 0u64 } else { ((*hi as i128) - (*lo as i128) + 1).min(i128::from(CAP)) as u64 };
                    Ok(len)
                }
                _ => Err("sweep-line progress expected stored set".into()),
            }
        }
        ProgressQuery::SetCard(d) => sum_store_values(pin, h, ProgressQuery::SetCard(d - 1)),
        ProgressQuery::FuncDomCard => {
            if tag(h) == TAG_STR {
                let id = u32::try_from(h >> crate::store::TAG_BITS).map_err(|_| "invalid str handle".to_owned())?;
                let s = Sym::try_from_id(id).ok_or_else(|| "unpublished str handle".to_owned())?;
                return Ok((s.as_str().chars().count() as u64).min(CAP));
            }
            let Some(node) = pin.node(h) else {
                return Err("sweep-line progress expected stored function/bag".into());
            };
            match &node.body {
                Body::Tuple(vs) => Ok((vs.len() as u64).min(CAP)),
                Body::Record(fs) => Ok((fs.len() as u64).min(CAP)),
                Body::Fcn(kv, _) => Ok(((kv.len() / 2) as u64).min(CAP)),
                _ => Err("sweep-line progress expected stored function/bag".into()),
            }
        }
    }
}

fn sum_store_values(pin: &StorePin<'_>, h: u64, inner: ProgressQuery<'_>) -> Result<u64, String> {
    let Some(node) = pin.node(h) else {
        return Err("sweep-line progress expected stored map".into());
    };
    let mut acc = 0u64;
    match &node.body {
        Body::Tuple(vs) => {
            for &v in vs.iter() {
                acc = acc.saturating_add(eval_store_progress(pin, v, inner)?).min(CAP);
            }
            Ok(acc)
        }
        Body::Record(fs) => {
            for &(_, v) in fs.iter() {
                acc = acc.saturating_add(eval_store_progress(pin, v, inner)?).min(CAP);
            }
            Ok(acc)
        }
        Body::Fcn(kv, _) => {
            let n = kv.len() / 2;
            for &v in &kv[n..] {
                acc = acc.saturating_add(eval_store_progress(pin, v, inner)?).min(CAP);
            }
            Ok(acc)
        }
        _ => Err("sweep-line progress expected stored map".into()),
    }
}
