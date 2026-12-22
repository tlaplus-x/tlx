//! TLC ordering of encoded elements, without decoding or allocating Values.
//!
//! The prefix plan is shared by the IR executor, JIT runtime and generated C:
//! each node is [opcode, encoding words, plan words, child count, children...].
//! `schema` owns the wire constants. C declarations are checked against it by
//! the independent Rust/C vector test; the JIT calls this Rust implementation.

use std::cmp::Ordering;
use std::sync::Arc;

use tlx_layout::layout_tree::{atom_all_comparable, union_arm_tlc_ranks};
use tlx_layout::{layout, LayoutNode, Shape};

/// Prefix-node ABI. Keep C's representation-specific loops, but check every
/// declaration against this schema rather than maintaining numeric accesses.
pub(crate) mod schema {
    macro_rules! schema {
        ($($name:ident: $ty:ty = $value:expr),* $(,)?) => {
            $(pub(crate) const $name: $ty = $value;)*

            #[cfg(test)]
            #[test]
            fn c_declarations_match_schema() {
                let assertions = [$(format!("_Static_assert(TLXC_ORDER_{} == {}, \"ordered schema: {}\");\n",
                    stringify!($name), $name, stringify!($name))),*].concat();
                let dir = tlx_testkit::TempDir::new("ordered-schema");
                let c = include_str!("cgen/runtime.h");
                for (header, valid) in [(c.to_owned(), true), (c.replace("TLXC_ORDER_SPAN = 2", "TLXC_ORDER_SPAN = 99"), false)] {
                    let source = dir.write("schema.c", &format!("#include <stdint.h>\n#include <string.h>\n{header}\n{assertions}"));
                    let result = std::process::Command::new("cc").args(["-std=c11", "-fsyntax-only"]).arg(source).output().unwrap();
                    assert_eq!(result.status.success(), valid, "{}", String::from_utf8_lossy(&result.stderr));
                    if !valid {
                        assert!(String::from_utf8_lossy(&result.stderr).contains("ordered schema: SPAN"));
                    }
                }
            }
        };
    }

    schema! {
        WORDS: u64 = 0,
        SET: u64 = 1,
        PRODUCT: u64 = 2,
        UNION: u64 = 3,
        SORTED_SET: u64 = 4,
        BITSET_RANKED: u64 = 5,
        UNION_RANKED: u64 = 6,
        PACKED_WORD: u64 = 7,
        OPCODE: usize = 0,
        WIDTH: usize = 1,
        SPAN: usize = 2,
        CHILDREN: usize = 3,
        HEADER: usize = 4,
        MAX_SORTED_SET_CARD: usize = 64,
    }
}

use schema::*;

pub(crate) fn order_safe(s: &Shape) -> bool {
    match s {
        Shape::Bool => true,
        Shape::Int { lo, hi } => lo <= hi,
        Shape::Atom(u) => !u.is_empty() && atom_all_comparable(u),
        // One value only: every comparison is equal whatever the encoding
        // (an empty set of an unobserved element, a fixed record of them).
        _ if s.cardinality() == Some(1) => true,
        // Canonical sorted-array sets store `[len, elem_0, ..., elem_{len-1}, 0...]`
        // sorted by raw word order. When `elem` is `order_safe`, raw word order
        // is TLC ascending order, `len` compares first, and zeroed tails match.
        Shape::Set { elem, max_card, witness }
            if *witness != tlx_layout::SetWitness::Dynamic
                && layout::bitset_universe(elem).is_none()
                && (*max_card == 0 || order_safe(elem)) =>
        {
            true
        }
        Shape::Record(fs) => fs.iter().all(|(_, f)| order_safe(f)),
        Shape::Tuple(es) => es.iter().all(order_safe),
        // A function of a fixed domain (without a trailing dynamic witness
        // word): every value of the shape has that domain, so TLC's comparison
        // (domains first, then the values in domain order) is the one of its
        // range's slots in that order.
        Shape::Fcn { range, witness, key_variants, .. } if *witness != tlx_layout::FcnWitness::Dynamic && key_variants.is_empty() => {
            order_safe(range)
        }
        // A sequence is a function on `1..n`: TLC compares the lengths first
        // and then the elements in order (`tlx_value::order::cmp_tuples`,
        // reached through `fcn_cmp`'s `length_order`), which is the word order
        // of the encoding (`len`, then `max_len` element slots, zero-padded
        // past the length): two sequences of different lengths differ in the
        // first word, and equal lengths compare their slots in order.
        Shape::Seq { elem, .. } => order_safe(elem),
        Shape::Union(arms) => {
            union_arm_tlc_ranks(arms).is_some_and(|ranks| ranks.iter().enumerate().all(|(i, &r)| r == i as u64))
                && arms.iter().all(order_safe)
        }
        _ => false,
    }
}

/// Word-aligned child of a `PRODUCT`, `UNION`, or `SORTED_SET` ordering plan.
#[derive(Clone)]
enum Part<'a> {
    /// A single `u64` word of packed MSB-first `order_safe` values (compared directly via `WORDS`).
    PackedWord,
    /// A single `u64` word containing packed sub-word fields where at least one
    /// field is not `order_safe` (e.g. a `<= 63`-bit `Set` bitset), compared
    /// field-by-field in declaration order via `PACKED_WORD`.
    PackedFields(Vec<(layout::BitPos, &'a Shape)>),
    /// `n` words holding a rank-ordered presence bitset (compared via `SET`).
    SetWords(usize),
    /// A word-aligned child shape.
    Shape(&'a Shape),
}

/// Decoded plan structure for a `Shape`, shared by construction and validation.
enum NodeSpec<'a> {
    Words,
    Set,
    Product(Vec<Part<'a>>),
    Union(Vec<Part<'a>>),
    UnionRanked { ranks: Vec<u64>, arms: Vec<Part<'a>> },
    SortedSet { elem: &'a Shape, max_card: usize },
    BitsetRanked { elem: &'a Shape, universe: u64 },
}

fn product_parts<'a>(shapes: impl IntoIterator<Item = &'a Shape>) -> Option<Vec<Part<'a>>> {
    let shapes: Vec<&'a Shape> = shapes.into_iter().collect();
    let fl = layout::FieldLayout::of_shapes(shapes.iter().copied());
    let mut parts = Vec::with_capacity(fl.word_groups().len());
    for g in fl.word_groups() {
        match g {
            layout::FieldGroup::Word { index, .. } => parts.push(Part::Shape(shapes[*index])),
            layout::FieldGroup::Packed { fields, .. } => {
                if fields.iter().all(|(idx, _)| order_safe(shapes[*idx])) {
                    parts.push(Part::PackedWord);
                } else if let [(idx, pos)] = &**fields {
                    if pos.shift == 0 {
                        parts.push(Part::Shape(shapes[*idx]));
                    } else {
                        parts.push(Part::PackedFields(vec![(*pos, shapes[*idx])]));
                    }
                } else {
                    let entries = fields.iter().map(|&(idx, pos)| (pos, shapes[idx])).collect();
                    parts.push(Part::PackedFields(entries));
                }
            }
        }
    }
    Some(parts)
}

fn slot_parts<'a>(slot: layout::SlotLayout, len: usize, elem: &'a Shape) -> Vec<Part<'a>> {
    match slot {
        layout::SlotLayout::Words(_) => vec![Part::Shape(elem); len],
        layout::SlotLayout::Bits { .. } => {
            let nwords = slot.array_words(len);
            if order_safe(elem) {
                vec![Part::PackedWord; nwords]
            } else {
                let mut per_word: Vec<Vec<(layout::BitPos, &'a Shape)>> = vec![Vec::new(); nwords];
                for i in 0..len {
                    let layout::FieldLoc::Bits(pos) = slot.loc(0, i) else { unreachable!() };
                    per_word[pos.word].push((pos, elem));
                }
                per_word.into_iter().map(Part::PackedFields).collect()
            }
        }
    }
}

/// The wire structure for `s`, shared by construction and validation.
fn node_spec(s: &Shape) -> Option<NodeSpec<'_>> {
    Some(match s {
        _ if order_safe(s) => NodeSpec::Words,
        Shape::Set { elem, witness, .. }
            if *witness != tlx_layout::SetWitness::Dynamic && layout::bitset_universe(elem).is_some_and(|n| n > 0) =>
        {
            let n = layout::bitset_universe(elem).unwrap();
            if LayoutNode::new(elem).is_rank_in_tlc_order() {
                NodeSpec::Set
            } else {
                // Verify `elem` itself has a valid TLC ordering plan before
                // committing to a ranked-bitset node.
                plan(elem)?;
                NodeSpec::BitsetRanked { elem, universe: n }
            }
        }
        Shape::Set { elem, max_card, witness }
            if *witness != tlx_layout::SetWitness::Dynamic
                && layout::bitset_universe(elem).is_none()
                && *max_card <= MAX_SORTED_SET_CARD
                && layout::words(elem) > 0 =>
        {
            NodeSpec::SortedSet { elem, max_card: *max_card }
        }
        Shape::Record(fs) => NodeSpec::Product(product_parts(fs.iter().map(|(_, s)| s))?),
        Shape::Tuple(es) => NodeSpec::Product(product_parts(es.iter())?),
        // One slot per domain element, in the shape's domain order.
        Shape::Fcn { dom, range, witness, key_variants } if *witness != tlx_layout::FcnWitness::Dynamic && key_variants.is_empty() => {
            let slot = layout::SlotLayout::of_fixed(range, dom.len());
            NodeSpec::Product(slot_parts(slot, dom.len(), range))
        }
        // A dense map over a rank-ordered key universe without a trailing
        // dynamic witness word: TLC compares domain cardinality then sorted
        // keys (`SET` on the presence bitset), then values in key order
        // (absent slots are zero in both operands, so `slot_parts` compares
        // present slots in ascending key order using `dims.slot`).
        Shape::Map { key, range, witness, .. }
            if *witness != tlx_layout::FcnWitness::Dynamic
                && layout::dense_map_dims(key, range, *witness).is_some()
                && LayoutNode::new(key).is_rank_in_tlc_order() =>
        {
            let dims = layout::dense_map_dims(key, range, *witness).unwrap();
            let mut parts = Vec::with_capacity(1 + dims.universe);
            parts.push(Part::SetWords(dims.bitset_words));
            parts.extend(slot_parts(dims.slot, dims.universe, range));
            NodeSpec::Product(parts)
        }
        Shape::Union(arms) => {
            let ranks = union_arm_tlc_ranks(arms)?;
            let parts = arms.iter().map(Part::Shape).collect();
            if ranks.iter().enumerate().all(|(i, &r)| r == i as u64) {
                NodeSpec::Union(parts)
            } else {
                NodeSpec::UnionRanked { ranks, arms: parts }
            }
        }
        _ => return None,
    })
}

/// Ranks `0..n` of `elem` sorted into ascending TLC order using `p`.
fn ranks_sorted_by_plan(p: &[u64], elem: &Shape, n: u64) -> Vec<usize> {
    let node = LayoutNode::new(elem);
    let k = node.words();
    let n = n as usize;
    let mut ws = vec![0; n * k];
    for i in 0..n {
        node.encode(&node.unrank(i as u64), &mut ws[i * k..(i + 1) * k]).expect("unrank fits");
    }
    let mut ranks: Vec<usize> = (0..n).collect();
    ranks.sort_unstable_by(|a, b| compare(p, &ws[a * k..], &ws[b * k..]));
    ranks
}

/// Only plans whose comparisons cannot raise a TLC incomparable-value error.
/// Collections with unknown element order stay boxed.
pub(crate) fn plan(s: &Shape) -> Option<Arc<[u64]>> {
    fn node(p: Part<'_>, out: &mut Vec<u64>) -> Option<()> {
        match p {
            Part::PackedWord => {
                out.extend([WORDS, 1, HEADER as u64, 0]);
                Some(())
            }
            Part::PackedFields(entries) => {
                let start = out.len();
                out.extend([PACKED_WORD, 1, 0, entries.len() as u64]);
                for (pos, fs) in entries {
                    out.push(((pos.shift as u64) << 8) | (pos.bits as u64));
                    node(Part::Shape(fs), out)?;
                }
                out[start + SPAN] = (out.len() - start) as u64;
                Some(())
            }
            Part::SetWords(w) => {
                out.extend([SET, w as u64, HEADER as u64, 0]);
                Some(())
            }
            Part::Shape(s) => {
                let start = out.len();
                let width = layout::words(s) as u64;
                match node_spec(s)? {
                    NodeSpec::Words => out.extend([WORDS, width, HEADER as u64, 0]),
                    NodeSpec::Set => out.extend([SET, width, HEADER as u64, 0]),
                    NodeSpec::Product(children) => {
                        out.extend([PRODUCT, width, 0, children.len() as u64]);
                        for c in children {
                            node(c, out)?;
                        }
                        out[start + SPAN] = (out.len() - start) as u64;
                    }
                    NodeSpec::Union(children) => {
                        out.extend([UNION, width, 0, children.len() as u64]);
                        for c in children {
                            node(c, out)?;
                        }
                        out[start + SPAN] = (out.len() - start) as u64;
                    }
                    NodeSpec::UnionRanked { ranks, arms } => {
                        out.extend([UNION_RANKED, width, 0, arms.len() as u64]);
                        out.extend(ranks);
                        for c in arms {
                            node(c, out)?;
                        }
                        out[start + SPAN] = (out.len() - start) as u64;
                    }
                    NodeSpec::SortedSet { elem, .. } => {
                        out.extend([SORTED_SET, width, 0, 1]);
                        node(Part::Shape(elem), out)?;
                        out[start + SPAN] = (out.len() - start) as u64;
                    }
                    NodeSpec::BitsetRanked { elem, universe } => {
                        let ep = plan(elem)?;
                        let order = ranks_sorted_by_plan(&ep, elem, universe);
                        out.extend([BITSET_RANKED, width, HEADER as u64 + universe, universe]);
                        out.extend(order.into_iter().map(|r| r as u64));
                    }
                }
                Some(())
            }
        }
    }
    let mut out = vec![];
    node(Part::Shape(s), &mut out)?;
    Some(out.into())
}

/// Borrowed plan whose complete tree and optional rank table match the shape.
/// Checking happens at the IR boundary; execution keeps the existing wire ABI.
pub(crate) struct CheckedPlan<'a> {
    tree: &'a [u64],
}

fn check_permutation(words: &[u64], n: u64, err_range: &'static str, err_dup: &'static str) -> Result<(), &'static str> {
    if words.len() as u64 != n {
        return Err(err_range);
    }
    let mut seen = vec![false; words.len()];
    for &w in words {
        if w >= n {
            return Err(err_range);
        }
        if std::mem::replace(&mut seen[w as usize], true) {
            return Err(err_dup);
        }
    }
    Ok(())
}

impl<'a> CheckedPlan<'a> {
    fn validate_tree(plan: &[u64], elem: &Shape) -> Result<usize, &'static str> {
        fn node(plan: &[u64], part: Part<'_>) -> Result<usize, &'static str> {
            let header = plan.get(..HEADER).ok_or("ordered iteration plan too short")?;
            let span = usize::try_from(header[SPAN]).map_err(|_| "ordered iteration plan length overflow")?;
            let plan = plan.get(..span).filter(|_| span >= HEADER).ok_or("ordered iteration plan length mismatch")?;
            let (expected_width, spec) = match part {
                Part::PackedWord => (1usize, NodeSpec::Words),
                Part::PackedFields(entries) => {
                    if header[OPCODE] != PACKED_WORD || header[WIDTH] != 1 || header[CHILDREN] != entries.len() as u64 {
                        return Err("ordered iteration plan opcode mismatch");
                    }
                    let mut offset = HEADER;
                    for (pos, fs) in entries {
                        let desc = *plan.get(offset).ok_or("ordered iteration packed field desc out of range")?;
                        let expected_desc = ((pos.shift as u64) << 8) | (pos.bits as u64);
                        if desc != expected_desc {
                            return Err("ordered iteration packed field descriptor mismatch");
                        }
                        offset += 1;
                        let rest = plan.get(offset..).ok_or("ordered iteration child span out of range")?;
                        let size = node(rest, Part::Shape(fs))?;
                        if rest[WIDTH] != 1 {
                            return Err("ordered iteration packed field width mismatch");
                        }
                        offset = offset.checked_add(size).ok_or("ordered iteration child span overflow")?;
                    }
                    if offset != span {
                        return Err("ordered iteration plan child spans do not fill node");
                    }
                    return Ok(span);
                }
                Part::SetWords(w) => (w, NodeSpec::Set),
                Part::Shape(shape) => (layout::words(shape), node_spec(shape).ok_or("ordered iteration shape has no ordering plan")?),
            };
            if header[WIDTH] != expected_width as u64 {
                return Err("ordered iteration plan width mismatch");
            }
            match spec {
                NodeSpec::Words => {
                    if header[OPCODE] != WORDS || header[CHILDREN] != 0 || span != HEADER {
                        return Err("ordered iteration plan opcode mismatch");
                    }
                }
                NodeSpec::Set => {
                    if header[OPCODE] != SET || header[CHILDREN] != 0 || span != HEADER || expected_width == 0 {
                        return Err("ordered iteration plan opcode mismatch");
                    }
                }
                NodeSpec::BitsetRanked { universe, .. } => {
                    if header[OPCODE] != BITSET_RANKED || header[CHILDREN] != universe {
                        return Err("ordered iteration plan opcode mismatch");
                    }
                    let expected_span = HEADER.checked_add(universe as usize).ok_or("ordered iteration plan length overflow")?;
                    if span != expected_span || expected_width != universe.div_ceil(64) as usize {
                        return Err("ordered iteration plan length mismatch");
                    }
                    check_permutation(
                        &plan[HEADER..span],
                        universe,
                        "ordered iteration bitset rank out of range",
                        "ordered iteration bitset ranks are not a permutation",
                    )?;
                }
                NodeSpec::SortedSet { elem, max_card } => {
                    if header[OPCODE] != SORTED_SET || header[CHILDREN] != 1 {
                        return Err("ordered iteration plan opcode mismatch");
                    }
                    let rest = plan.get(HEADER..).ok_or("ordered iteration child span out of range")?;
                    let size = node(rest, Part::Shape(elem))?;
                    if HEADER + size != span {
                        return Err("ordered iteration plan child spans do not fill node");
                    }
                    let total = rest[WIDTH]
                        .checked_mul(max_card as u64)
                        .and_then(|w| w.checked_add(1))
                        .ok_or("ordered iteration child width overflow")?;
                    if header[WIDTH] != total {
                        return Err("ordered iteration plan child width mismatch");
                    }
                }
                NodeSpec::Product(children) => {
                    if header[OPCODE] != PRODUCT || header[CHILDREN] != children.len() as u64 {
                        return Err("ordered iteration plan opcode mismatch");
                    }
                    let (mut offset, mut sum) = (HEADER, 0u64);
                    for child in children {
                        let rest = plan.get(offset..).ok_or("ordered iteration child span out of range")?;
                        let size = node(rest, child)?;
                        sum = sum.checked_add(rest[WIDTH]).ok_or("ordered iteration child width overflow")?;
                        offset = offset.checked_add(size).ok_or("ordered iteration child span overflow")?;
                    }
                    if offset != span || header[WIDTH] != sum {
                        return Err("ordered iteration plan child width mismatch");
                    }
                }
                NodeSpec::Union(children) => {
                    if header[OPCODE] != UNION || header[CHILDREN] != children.len() as u64 {
                        return Err("ordered iteration plan opcode mismatch");
                    }
                    let (mut offset, mut max) = (HEADER, 0u64);
                    for child in children {
                        let rest = plan.get(offset..).ok_or("ordered iteration child span out of range")?;
                        let size = node(rest, child)?;
                        max = max.max(rest[WIDTH]);
                        offset = offset.checked_add(size).ok_or("ordered iteration child span overflow")?;
                    }
                    let width = max.checked_add(1).ok_or("ordered iteration union width overflow")?;
                    if offset != span || header[WIDTH] != width {
                        return Err("ordered iteration plan child width mismatch");
                    }
                }
                NodeSpec::UnionRanked { ranks, arms } => {
                    if header[OPCODE] != UNION_RANKED || header[CHILDREN] != arms.len() as u64 {
                        return Err("ordered iteration plan opcode mismatch");
                    }
                    let mut offset = HEADER.checked_add(arms.len()).ok_or("ordered iteration plan length overflow")?;
                    let plan_ranks = plan.get(HEADER..offset).ok_or("ordered iteration plan too short")?;
                    if plan_ranks != ranks.as_slice() {
                        return Err("ordered iteration union rank table mismatch");
                    }
                    let mut max = 0u64;
                    for child in arms {
                        let rest = plan.get(offset..).ok_or("ordered iteration child span out of range")?;
                        let size = node(rest, child)?;
                        max = max.max(rest[WIDTH]);
                        offset = offset.checked_add(size).ok_or("ordered iteration child span overflow")?;
                    }
                    let width = max.checked_add(1).ok_or("ordered iteration union width overflow")?;
                    if offset != span || header[WIDTH] != width {
                        return Err("ordered iteration plan child width mismatch");
                    }
                }
            }
            Ok(span)
        }
        node(plan, Part::Shape(elem))
    }

    pub(crate) fn new(plan: &'a [u64], elem: &Shape) -> Result<Self, &'static str> {
        let root = Self::validate_tree(plan, elem)?;
        let keys = &plan[root..];
        let ranks = layout::bitset_universe(elem).unwrap_or(0);
        if keys.len() as u64 != ranks {
            return Err("ordered iteration rank key count mismatch");
        }
        check_permutation(keys, ranks, "ordered iteration rank key out of range", "ordered iteration rank keys are not a permutation")?;
        Ok(Self { tree: &plan[..root] })
    }

    /// Validate a tree-only order plan (no trailing rank-key permutation table),
    /// used by `SortedMapKeys` which sorts encoded key words directly.
    #[allow(dead_code)]
    pub(crate) fn new_tree(plan: &'a [u64], elem: &Shape) -> Result<Self, &'static str> {
        let root = Self::validate_tree(plan, elem)?;
        if !plan[root..].is_empty() {
            return Err("ordered iteration tree plan has unexpected trailing words");
        }
        Ok(Self { tree: &plan[..root] })
    }

    pub(crate) fn width(&self) -> usize {
        // Validation equated this word to layout::words(elem), a usize.
        self.tree[WIDTH] as usize
    }
}

fn cmp_bitset_words(a: &[u64], b: &[u64], w: usize) -> Ordering {
    // SetEnumValue.compareTo compares cardinality, then the sorted
    // elements. At equal cardinality the least differing bit tells
    // which set has the smaller next element (numeric bitset order
    // does not: {1,4} sorts before {2,3}).
    if w == 1 {
        let c = a[0].count_ones().cmp(&b[0].count_ones());
        if c != Ordering::Equal || a[0] == b[0] {
            return c;
        }
        let bit = 1u64 << (a[0] ^ b[0]).trailing_zeros();
        return if a[0] & bit != 0 { Ordering::Less } else { Ordering::Greater };
    }
    let ca: u32 = a[..w].iter().map(|x| x.count_ones()).sum();
    let cb: u32 = b[..w].iter().map(|x| x.count_ones()).sum();
    let c = ca.cmp(&cb);
    if c != Ordering::Equal {
        return c;
    }
    for i in 0..w {
        let diff = a[i] ^ b[i];
        if diff != 0 {
            let bit = 1u64 << diff.trailing_zeros();
            return if a[i] & bit != 0 { Ordering::Less } else { Ordering::Greater };
        }
    }
    Ordering::Equal
}

pub(crate) fn compare(p: &[u64], a: &[u64], b: &[u64]) -> Ordering {
    match p[OPCODE] {
        WORDS => a[..p[WIDTH] as usize].cmp(&b[..p[WIDTH] as usize]),
        SET => cmp_bitset_words(a, b, p[WIDTH] as usize),
        PRODUCT => {
            let (mut child, mut off) = (HEADER, 0);
            for _ in 0..p[CHILDREN] {
                let c = compare(&p[child..], &a[off..], &b[off..]);
                if c != Ordering::Equal {
                    return c;
                }
                off += p[child + WIDTH] as usize;
                child += p[child + SPAN] as usize;
            }
            Ordering::Equal
        }
        UNION => {
            let c = a[0].cmp(&b[0]);
            if c != Ordering::Equal {
                return c;
            }
            let mut child = HEADER;
            for _ in 0..a[0] {
                child += p[child + SPAN] as usize;
            }
            compare(&p[child..], &a[1..], &b[1..])
        }
        SORTED_SET => {
            let (la, lb) = (a[0] as usize, b[0] as usize);
            let c = la.cmp(&lb);
            if c != Ordering::Equal || la == 0 {
                return c;
            }
            let child = &p[HEADER..];
            let ew = child[WIDTH] as usize;
            if la == 1 {
                return compare(child, &a[1..], &b[1..]);
            }
            if a[1..1 + la * ew] == b[1..1 + la * ew] {
                return Ordering::Equal;
            }
            let mut oa = [0u64; MAX_SORTED_SET_CARD];
            let mut ob = [0u64; MAX_SORTED_SET_CARD];
            indices(child, a, &mut oa[..la]);
            indices(child, b, &mut ob[..la]);
            for i in 0..la {
                let c = compare(child, &a[1 + oa[i] as usize * ew..], &b[1 + ob[i] as usize * ew..]);
                if c != Ordering::Equal {
                    return c;
                }
            }
            Ordering::Equal
        }
        BITSET_RANKED => {
            let w = p[WIDTH] as usize;
            let ca: u32 = a[..w].iter().map(|x| x.count_ones()).sum();
            let cb: u32 = b[..w].iter().map(|x| x.count_ones()).sum();
            let c = ca.cmp(&cb);
            if c != Ordering::Equal || a[..w] == b[..w] {
                return c;
            }
            let n = p[CHILDREN] as usize;
            for &r in &p[HEADER..HEADER + n] {
                let r = r as usize;
                let ba = (a[r >> 6] >> (r & 63)) & 1;
                let bb = (b[r >> 6] >> (r & 63)) & 1;
                if ba != bb {
                    return if ba != 0 { Ordering::Less } else { Ordering::Greater };
                }
            }
            Ordering::Equal
        }
        UNION_RANKED => {
            let k = p[CHILDREN] as usize;
            let (ta, tb) = (a[0] as usize, b[0] as usize);
            let c = p[HEADER + ta].cmp(&p[HEADER + tb]);
            if c != Ordering::Equal {
                return c;
            }
            let mut child = HEADER + k;
            for _ in 0..ta {
                child += p[child + SPAN] as usize;
            }
            compare(&p[child..], &a[1..], &b[1..])
        }
        PACKED_WORD => {
            let (wa, wb) = (a[0], b[0]);
            if wa == wb {
                return Ordering::Equal;
            }
            let mut child = HEADER;
            for _ in 0..p[CHILDREN] {
                let desc = p[child];
                let shift = (desc >> 8) as u32;
                let bits = (desc & 0xff) as u32;
                let mask = (1u64 << bits) - 1;
                let fa = (wa >> shift) & mask;
                let fb = (wb >> shift) & mask;
                if fa != fb {
                    let c = compare(&p[child + 1..], &[fa], &[fb]);
                    if c != Ordering::Equal {
                        return c;
                    }
                }
                child += 1 + p[child + 1 + SPAN] as usize;
            }
            Ordering::Equal
        }
        _ => unreachable!("invalid encoded order plan"),
    }
}

/// Sort element indices, retaining the canonical encoding of the original set.
pub(crate) fn indices(p: &[u64], set: &[u64], out: &mut [u64]) {
    indices_strided(p, set, p[WIDTH] as usize, out);
}

/// Initialize the cardinality-sized output prefix without clearing its storage.
#[allow(dead_code)] // used by jit/rt.rs; included via #[path] in tests/encoded_order.rs
pub(crate) fn indices_uninit(p: &[u64], set: &[u64], out: &mut [std::mem::MaybeUninit<u64>]) {
    indices_strided_uninit(p, set, p[WIDTH] as usize, out);
}

/// Sort indices of `data[0]` strided elements (each `stride` words apart,
/// comparing the leading `p[WIDTH]` words), writing into `out`.
pub(crate) fn indices_strided(p: &[u64], data: &[u64], stride: usize, out: &mut [u64]) {
    // SAFETY: MaybeUninit<u64> has the same layout as u64. The exclusive
    // borrow is retained, and indices_strided_uninit only writes initialized
    // words, so this slice remains initialized even if an input causes a panic.
    let out = unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr().cast(), out.len()) };
    indices_strided_uninit(p, data, stride, out);
}

/// Initialize the cardinality-sized output prefix for strided elements
/// (`data = [len, entry_0, ...]`, stride `stride` words per entry).
pub(crate) fn indices_strided_uninit(p: &[u64], data: &[u64], stride: usize, out: &mut [std::mem::MaybeUninit<u64>]) {
    for i in 0..data[0] as usize {
        let mut j = i;
        let x = &data[1 + i * stride..];
        while j > 0 {
            // SAFETY: iterations 0..i initialized that prefix; shifts only
            // copy initialized words, and 0 <= j - 1 < i throughout this loop.
            let prev = unsafe { out[j - 1].assume_init() };
            if !compare(p, x, &data[1 + prev as usize * stride..]).is_lt() {
                break;
            }
            out[j].write(prev);
            j -= 1;
        }
        out[j].write(i as u64);
    }
}

/// Append rank -> TLC-order keys for a finite bitset universe. Only the
/// present ranks are sorted during a call; no scan of the whole universe.
pub(crate) fn with_rank_keys(p: Arc<[u64]>, elem: &Shape, n: u64) -> Arc<[u64]> {
    let ranks = ranks_sorted_by_plan(&p, elem, n);
    let mut out = p.to_vec();
    let off = out.len();
    out.resize(off + n as usize, 0);
    for (key, rank) in ranks.into_iter().enumerate() {
        out[off + rank] = key as u64;
    }
    out.into()
}

pub(crate) fn bit_indices(keys: &[u64], set: &[u64], out: &mut [u64]) -> usize {
    // SAFETY: equal layouts and the original exclusive borrow are retained;
    // bit_indices_uninit writes initialized words only, including on panic.
    let out = unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr().cast(), out.len()) };
    bit_indices_uninit(keys, set, out)
}

/// Initialize and return only the present-rank prefix of the output storage.
pub(crate) fn bit_indices_uninit(keys: &[u64], set: &[u64], out: &mut [std::mem::MaybeUninit<u64>]) -> usize {
    let mut n = 0;
    for (i, word) in set.iter().enumerate() {
        let mut b = *word;
        while b != 0 {
            let r = i * 64 + b.trailing_zeros() as usize;
            b &= b - 1;
            let mut j = n;
            while j > 0 {
                // SAFETY: previous ranks initialized 0..n. Shifts preserve
                // initialization, and j - 1 is strictly within that prefix.
                let prev = unsafe { out[j - 1].assume_init() };
                if keys[r] >= keys[prev as usize] {
                    break;
                }
                out[j].write(prev);
                j -= 1;
            }
            out[j].write(r as u64);
            n += 1;
        }
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_value::intern::Sym;
    use tlx_value::Value;

    #[test]
    fn encoded_records_and_nullable_sets_follow_tlc() {
        let set = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 4 }), max_card: 4, witness: tlx_layout::SetWitness::Enumerated };
        let nullable = Shape::Union(Arc::from(vec![Shape::Atom(Arc::from(vec![Value::model_value("NULL")])), set.clone()]));
        let shape = Shape::Record(Arc::from(vec![(Sym::new("members"), set), (Sym::new("newMembers"), nullable)]));
        let p = plan(&shape).unwrap();
        assert!(!order_safe(&shape));
        let n = layout::words(&shape);
        let mut samples = vec![];
        for r in 0..shape.cardinality().unwrap() {
            let v = layout::unrank(&shape, r);
            let mut w = vec![0; n];
            layout::encode(&shape, &v, &mut w).unwrap();
            samples.push((v, w));
        }
        for (a, aw) in &samples {
            for (b, bw) in &samples {
                assert_eq!(compare(&p, aw, bw), tlx_value::order::cmp_tlc(a, b).unwrap(), "{a} vs {b}");
            }
        }
    }

    /// The plan of every shape that holds a sequence must order like the
    /// interpreter: `compare` over all encoded pairs, sequences of every
    /// length included.
    fn assert_plan_matches_tlc(shape: &Shape) {
        let p = plan(shape).expect("plan");
        let n = layout::words(shape);
        let mut samples = vec![];
        for r in 0..shape.cardinality().expect("cardinality") {
            let v = layout::unrank(shape, r);
            let mut w = vec![0; n];
            layout::encode(shape, &v, &mut w).unwrap();
            samples.push((v, w));
        }
        for (a, aw) in &samples {
            for (b, bw) in &samples {
                assert_eq!(compare(&p, aw, bw), tlx_value::order::cmp_tlc(a, b).unwrap(), "{a} vs {b}");
            }
        }
    }

    #[test]
    fn sequences_of_every_length_follow_tlc_order() {
        let seq = Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 3 }), max_len: 2 };
        assert!(order_safe(&seq));
        assert_plan_matches_tlc(&seq);
        // Nested in a record, as CCF's `history` entries hold their
        // `observed` sequence.
        let rec =
            |name: &str| Shape::Record(Arc::from(vec![(Sym::new(name), Shape::Int { lo: 0, hi: 1 }), (Sym::new("observed"), seq.clone())]));
        assert_plan_matches_tlc(&rec("i"));
        // And in the arms of a union of records (`{history[i] : ...}`).
        let union = Shape::Union(Arc::from(vec![rec("i"), rec("j")]));
        assert!(order_safe(&union));
        assert_plan_matches_tlc(&union);
    }

    #[test]
    fn mixed_packed_scalars_and_sets_follow_tlc_order() {
        // Sub-word packed record (1 + 2 + 3 + 1 = 7 bits -> 1 word with PACKED_WORD).
        let set = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
        let shape = Shape::Record(Arc::from(vec![
            (Sym::new("a"), Shape::Bool),
            (Sym::new("b"), Shape::Int { lo: 0, hi: 2 }),
            (Sym::new("s"), set.clone()),
            (Sym::new("c"), Shape::Bool),
        ]));
        assert!(!order_safe(&shape));
        assert_eq!(layout::words(&shape), 1);
        assert_plan_matches_tlc(&shape);

        // Multi-word record mixing packed word + word-aligned non-order-safe set.
        let big_set = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 64 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated };
        let multi = Shape::Record(Arc::from(vec![
            (Sym::new("a"), Shape::Bool),
            (Sym::new("s"), set),
            (Sym::new("big"), big_set),
            (Sym::new("c"), Shape::Bool),
        ]));
        assert!(!order_safe(&multi));
        assert_eq!(layout::words(&multi), 3);
        assert!(plan(&multi).is_some());
    }

    #[test]
    fn maps_and_record_unions_with_maps_follow_tlc_order() {
        let int_map = Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 3 }),
            range: Box::new(Shape::Int { lo: 0, hi: 2 }),
            max_card: 3,
            witness: tlx_layout::FcnWitness::Enumerated,
        };
        assert!(!order_safe(&int_map));
        assert_plan_matches_tlc(&int_map);

        // Map with a non-order_safe range (bitset) and atom keys.
        let mut atom_vals = vec![Value::model_value("a"), Value::model_value("b")];
        atom_vals.sort();
        let atoms = Shape::Atom(Arc::from(atom_vals));
        let set_range =
            Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated };
        let set_map = Shape::Map {
            key: Box::new(atoms.clone()),
            range: Box::new(set_range),
            max_card: 2,
            witness: tlx_layout::FcnWitness::Enumerated,
        };
        assert_plan_matches_tlc(&set_map);

        // Union of records where one arm carries a Map (Kafka message union pattern).
        let msg_a =
            Shape::Record(Arc::from(vec![(Sym::new("dest"), Shape::Int { lo: 1, hi: 2 }), (Sym::new("tag"), Shape::Int { lo: 0, hi: 0 })]));
        let msg_b = Shape::Record(Arc::from(vec![
            (Sym::new("dest"), atoms),
            (Sym::new("epochs"), int_map),
            (Sym::new("tag"), Shape::Int { lo: 1, hi: 1 }),
        ]));
        let union = Shape::Union(Arc::from(vec![msg_a, msg_b]));
        assert_plan_matches_tlc(&union);

        // Dynamic-witness maps stay boxed (trailing witness word must not affect order).
        let dyn_map = Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 2 }),
            range: Box::new(Shape::Int { lo: 0, hi: 1 }),
            max_card: 2,
            witness: tlx_layout::FcnWitness::Dynamic,
        };
        assert!(plan(&dyn_map).is_none());
    }

    fn rec_shape(mut fields: Vec<(Sym, Shape)>) -> Shape {
        fields.sort_by_key(|f| f.0);
        Shape::Record(Arc::from(fields))
    }

    #[test]
    fn incomparable_unions_and_oversized_sorted_sets_stay_boxed() {
        let union = Shape::Union(Arc::from(vec![Shape::Bool, Shape::Int { lo: 0, hi: 1 }]));
        assert!(plan(&union).is_none());
        let typed = Shape::Union(Arc::from(vec![Shape::Atom(Arc::from(vec![Value::model_value("m_NULL")])), Shape::Bool]));
        assert!(plan(&typed).is_none());
        // Cross-arm Set vs Map is TLC-incomparable and must stay boxed.
        let set = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated };
        let map = Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 2 }),
            range: Box::new(Shape::Int { lo: 0, hi: 1 }),
            max_card: 2,
            witness: tlx_layout::FcnWitness::Enumerated,
        };
        assert!(plan(&Shape::Union(Arc::from(vec![set.clone(), map]))).is_none());
        // Mixed Str + typed ModelValue atom universe is TLC-incomparable.
        let mut mixed_atoms = vec![Value::Str(Sym::new("a")), Value::model_value("t_1")];
        mixed_atoms.sort();
        let bad_atom = Shape::Atom(Arc::from(mixed_atoms));
        assert!(!order_safe(&bad_atom));
        assert!(plan(&bad_atom).is_none());
        // Packed scalar field holding an incomparable atom inside a record must not use PackedWord.
        let bad_rec = rec_shape(vec![(Sym::new("a"), bad_atom), (Sym::new("s"), set.clone())]);
        assert!(plan(&bad_rec).is_none());
        // Non-order-safe sorted set exceeding MAX_SORTED_SET_CARD stays boxed.
        let big_elem = rec_shape(vec![(Sym::new("id"), Shape::Int { lo: 0, hi: 10000 }), (Sym::new("s"), set)]);
        assert!(plan(&Shape::Set {
            elem: Box::new(big_elem),
            max_card: MAX_SORTED_SET_CARD + 1,
            witness: tlx_layout::SetWitness::Enumerated
        })
        .is_none());
    }

    #[test]
    fn multi_word_and_composite_bitsets_follow_tlc() {
        // Multi-word (> 64 bits) scalar bitset uses SET over 2 words.
        let wide = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 64 }), max_card: 65, witness: tlx_layout::SetWitness::Enumerated };
        let wp = plan(&wide).expect("wide scalar bitset plan");
        assert_eq!(wp[OPCODE], SET);
        assert_eq!(wp[WIDTH], 2);
        CheckedPlan::new_tree(&wp, &wide).unwrap();
        let vals = [
            Value::set_from(vec![]).unwrap(),
            Value::set_from(vec![Value::Int(0)]).unwrap(),
            Value::set_from(vec![Value::Int(64)]).unwrap(),
            Value::set_from(vec![Value::Int(0), Value::Int(64)]).unwrap(),
            Value::set_from(vec![Value::Int(1), Value::Int(63)]).unwrap(),
            Value::set_from(vec![Value::Int(63), Value::Int(64)]).unwrap(),
        ];
        let encs: Vec<Vec<u64>> = vals
            .iter()
            .map(|v| {
                let mut w = vec![0; 2];
                layout::encode(&wide, v, &mut w).unwrap();
                w
            })
            .collect();
        for (i, a) in vals.iter().enumerate() {
            for (j, b) in vals.iter().enumerate() {
                assert_eq!(compare(&wp, &encs[i], &encs[j]), tlx_value::order::cmp_tlc(a, b).unwrap(), "{a} vs {b}");
            }
        }

        // Composite rank-ordered bitset (Record of scalars) uses SET directly.
        let rec = rec_shape(vec![(Sym::new("a"), Shape::Int { lo: 1, hi: 2 }), (Sym::new("b"), Shape::Bool)]);
        let rec_set = Shape::Set { elem: Box::new(rec), max_card: 4, witness: tlx_layout::SetWitness::Enumerated };
        let rp = plan(&rec_set).expect("composite rank-ordered bitset plan");
        assert_eq!(rp[OPCODE], SET);
        assert_plan_matches_tlc(&rec_set);

        // Composite non-rank-ordered bitset (Set of Set) uses BITSET_RANKED.
        let inner = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
        let nested = Shape::Set { elem: Box::new(inner), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
        let np = plan(&nested).expect("ranked bitset plan");
        assert_eq!(np[OPCODE], BITSET_RANKED);
        CheckedPlan::new_tree(&np, &nested).unwrap();
        assert_plan_matches_tlc(&nested);
    }

    #[test]
    fn sorted_sets_and_multi_arm_unions_follow_tlc() {
        // Order-safe sorted set is raw-word-ordered (`order_safe == true`).
        let big_int = Shape::Int { lo: 0, hi: 10000 };
        let os_set = Shape::Set { elem: Box::new(big_int.clone()), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
        assert!(order_safe(&os_set));
        let p = plan(&os_set).unwrap();
        assert_eq!(p[OPCODE], WORDS);

        // Non-order-safe sorted set uses SORTED_SET.
        let bit = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
        let elem = rec_shape(vec![(Sym::new("id"), big_int), (Sym::new("s"), bit.clone())]);
        let sset = Shape::Set { elem: Box::new(elem), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
        assert!(!order_safe(&sset));
        let sp = plan(&sset).expect("SORTED_SET plan");
        assert_eq!(sp[OPCODE], SORTED_SET);
        CheckedPlan::new_tree(&sp, &sset).unwrap();
        let mk_rec = |id: i64, xs: &[i64]| {
            Value::record(vec![
                (Sym::new("id"), Value::Int(id)),
                (Sym::new("s"), Value::set_from(xs.iter().map(|&x| Value::Int(x)).collect()).unwrap()),
            ])
        };
        let sets = [
            Value::set_from(vec![]).unwrap(),
            Value::set_from(vec![mk_rec(0, &[1, 3])]).unwrap(),
            Value::set_from(vec![mk_rec(0, &[2])]).unwrap(),
            Value::set_from(vec![mk_rec(0, &[1, 3]), mk_rec(0, &[2])]).unwrap(),
            Value::set_from(vec![mk_rec(0, &[1, 2]), mk_rec(0, &[3])]).unwrap(),
            Value::set_from(vec![mk_rec(1, &[1]), mk_rec(0, &[2, 3])]).unwrap(),
        ];
        let nw = layout::words(&sset);
        let encs: Vec<Vec<u64>> = sets
            .iter()
            .map(|v| {
                let mut w = vec![0; nw];
                layout::encode(&sset, v, &mut w).unwrap();
                w
            })
            .collect();
        for (i, a) in sets.iter().enumerate() {
            for (j, b) in sets.iter().enumerate() {
                assert_eq!(compare(&sp, &encs[i], &encs[j]), tlx_value::order::cmp_tlc(a, b).unwrap(), "{a} vs {b}");
            }
        }

        // Multi-arm union: [UntypedModelAtom, RecordA(with Set), RecordB] uses UNION.
        let mut rec_arms = vec![rec_shape(vec![(Sym::new("a"), bit.clone())]), rec_shape(vec![(Sym::new("b"), Shape::Bool)])];
        rec_arms.sort_by_key(Shape::kind_key);
        let mut multi_arms = vec![Shape::Atom(Arc::from(vec![Value::model_value("NULL")]))];
        multi_arms.extend(rec_arms);
        let multi = Shape::Union(Arc::from(multi_arms));
        let mp = plan(&multi).expect("multi-arm union plan");
        assert_eq!(mp[OPCODE], UNION);
        assert_plan_matches_tlc(&multi);

        // Equal-length Record vs Tuple is incomparable in TLC -> no plan.
        let rec_1 = rec_shape(vec![(Sym::new("a"), Shape::Bool)]);
        let tup_1 = Shape::Tuple(Arc::from(vec![Shape::Bool]));
        assert!(plan(&Shape::Union(Arc::from(vec![rec_1, tup_1.clone()]))).is_none());

        // Non-identity TLC arm order: distinct-length [Record([a, b]), Tuple([Bool])] uses UNION_RANKED.
        let rec_2 = rec_shape(vec![(Sym::new("a"), Shape::Bool), (Sym::new("b"), Shape::Bool)]);
        let ranked_u = Shape::Union(Arc::from(vec![rec_2, tup_1]));
        assert!(!order_safe(&ranked_u));
        let rup = plan(&ranked_u).expect("UNION_RANKED plan");
        assert_eq!(rup[OPCODE], UNION_RANKED);
        CheckedPlan::new_tree(&rup, &ranked_u).unwrap();
        assert_plan_matches_tlc(&ranked_u);
    }
}
