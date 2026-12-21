//! Shape lattice join, homogenization, and TLA+ equal-alias arm merging.

use std::sync::Arc;

use tlx_value::{Sym, Value};

use super::{
    fcn_dom_exact_eq, fcn_dom_matches_record, fcn_dom_matches_tuple, map_shape, same_field_names, set_shape_with_witness, values_exact_eq,
    FcnWitness, Shape, MAX_TUPLE_ARMS, MAX_UNION_ARMS,
};

/// Join family of a shape: shapes of the same family are joined
/// componentwise, different families become union arms. This is coarser than
/// `KindKey`: tuples of any length and sequences form one family (their join
/// is a `Seq`, or tuple arms by length, see `join_seq_like`), and functions
/// with any domain form one family (their join is `Dyn` when the domains
/// differ).
#[derive(PartialEq, Eq)]
enum Family<'a> {
    Bool,
    Int,
    Atom,
    Set,
    Fcn,
    Record(&'a [(Sym, Shape)]),
    SeqLike,
}

fn family(s: &Shape) -> Option<Family<'_>> {
    Some(match s {
        Shape::Bool => Family::Bool,
        Shape::Int { .. } => Family::Int,
        Shape::Atom(_) => Family::Atom,
        Shape::Set { .. } => Family::Set,
        Shape::Fcn { .. } | Shape::Map { .. } => Family::Fcn,
        Shape::Record(fs) => Family::Record(fs),
        Shape::Tuple(_) | Shape::Seq { .. } => Family::SeqLike,
        Shape::Never | Shape::Union(_) | Shape::Dyn | Shape::Ref(_) => return None,
    })
}

fn same_family(a: &Shape, b: &Shape) -> bool {
    match (family(a), family(b)) {
        (Some(Family::Record(x)), Some(Family::Record(y))) => same_field_names(x, y),
        (Some(Family::Record(_)), _) | (_, Some(Family::Record(_))) => false,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

impl Shape {
    /// Make tuples whose components all belong to one family homogeneous
    /// (every position gets the join of all positions), recursively. Such
    /// tuples usually model arrays indexed by a variable (`f[i]`), which
    /// can only be compiled to a dynamic index if all slots have the same
    /// encoding; it also avoids one layout miss per position.
    pub fn homogenize(&self) -> Shape {
        match self {
            Shape::Set { elem, max_card, witness } => set_shape_with_witness(elem.homogenize(), *max_card, *witness),
            Shape::Seq { elem, max_len } => Shape::Seq { elem: Box::new(elem.homogenize()), max_len: *max_len },
            Shape::Fcn { dom, range, witness, key_variants } => {
                Shape::Fcn { dom: dom.clone(), range: Box::new(range.homogenize()), witness: *witness, key_variants: key_variants.clone() }
            }
            Shape::Map { key, range, max_card, witness } => {
                Shape::Map { key: key.clone(), range: Box::new(range.homogenize()), max_card: *max_card, witness: *witness }
            }
            Shape::Record(fs) => Shape::Record(fs.iter().map(|(k, f)| (*k, f.homogenize())).collect()),
            Shape::Union(arms) => Shape::Union(arms.iter().map(Shape::homogenize).collect()),
            Shape::Tuple(es) => {
                let es: Vec<Shape> = es.iter().map(Shape::homogenize).collect();
                if es.len() >= 2 {
                    let j = es[1..].iter().fold(es[0].clone(), |acc, e| acc.join(e));
                    // One family, or already-mixed slots (some position is a
                    // union): an array whose slots share one encoding.
                    let one_family = es.windows(2).all(|w| same_family(&w[0], &w[1])) && !matches!(j, Shape::Union(_));
                    let mixed = es.iter().any(|e| matches!(e, Shape::Union(_))) && matches!(j, Shape::Union(_));
                    if (one_family || mixed) && !matches!(j, Shape::Dyn) && es.iter().all(|e| j.covers(e)) {
                        return Shape::Tuple(vec![j; es.len()].into());
                    }
                }
                Shape::Tuple(es.into())
            }
            _ => self.clone(),
        }
    }

    /// Whether every value of `other` is a value of `self` (structural, for
    /// shapes of the same family).
    fn covers(&self, other: &Shape) -> bool {
        self.join(other) == *self
    }

    /// Least upper bound (with collapse to `Dyn` when unions grow too large).
    pub fn join(&self, other: &Shape) -> Shape {
        match (self, other) {
            (Shape::Never, x) | (x, Shape::Never) => return x.clone(),
            (Shape::Dyn | Shape::Ref(_), _) | (_, Shape::Dyn | Shape::Ref(_)) => return Shape::Dyn,
            _ => {}
        }
        if is_seq_like(self) && is_seq_like(other) {
            let mut arms = join_seq_like(vec![self.clone(), other.clone()]);
            return if arms.len() == 1 { arms.pop().unwrap() } else { Shape::Union(Arc::from(arms)) };
        }
        if same_family(self, other) {
            return join_same(self, other);
        }
        // Tuples are functions on `1..n` (the empty one, `<<>>`, is also an
        // empty function): with a fixed-domain function over the exact same
        // domain they stay a fixed-domain `Fcn` with a dynamic witness; with
        // other functions/maps they form a `Map`.
        match (self, other) {
            (Shape::Tuple(es), Shape::Fcn { dom, range, .. }) | (Shape::Fcn { dom, range, .. }, Shape::Tuple(es))
                if fcn_dom_matches_tuple(dom, es.len()) =>
            {
                let rr = join_all(es.iter().cloned()).join(range);
                return Shape::Fcn { dom: dom.clone(), range: Box::new(rr), witness: FcnWitness::Dynamic, key_variants: Arc::from([]) };
            }
            (s @ (Shape::Tuple(_) | Shape::Seq { .. }), m @ (Shape::Fcn { .. } | Shape::Map { .. }))
            | (m @ (Shape::Fcn { .. } | Shape::Map { .. }), s @ (Shape::Tuple(_) | Shape::Seq { .. })) => {
                let (k, r, mc, w) = map_view(m);
                let (e, n) = seq_view(s);
                let w = w.join(FcnWitness::Interval);
                if n == 0 {
                    return map_shape(k, r, mc, w);
                }
                let j = map_shape(k.join(&Shape::Int { lo: 1, hi: n as i64 }), r.join(&e), mc.max(n), w);
                if j != Shape::Dyn || equal_values_possible(s, m) {
                    return j;
                }
            }
            _ => {}
        }
        let mut arms: Vec<Shape> = Vec::new();
        let mut seqs: Vec<Shape> = Vec::new();
        for b in arms_of(self).iter().chain(arms_of(other)) {
            if is_seq_like(b) {
                seqs.push(b.clone());
                continue;
            }
            match arms.iter().position(|a| same_family(a, b)) {
                Some(i) => {
                    let j = join_same(&arms[i], b);
                    if j == Shape::Dyn {
                        return Shape::Dyn;
                    }
                    arms[i] = j;
                }
                None => arms.push(b.clone()),
            }
        }
        if !seqs.is_empty() {
            arms.extend(join_seq_like(seqs));
        }
        if !merge_equal_arms(&mut arms) {
            crate::decisions::note(|| "Dyn: equal values would fall into different union arms".to_string());
            return Shape::Dyn;
        }
        if arms.len() == 1 {
            return arms.pop().unwrap();
        }
        if arms.len() > MAX_UNION_ARMS {
            crate::decisions::note(|| format!("Dyn: values of more than {MAX_UNION_ARMS} kinds (union arms)"));
            return Shape::Dyn;
        }
        arms.sort_by_cached_key(|a| a.kind_key());
        Shape::Union(Arc::from(arms))
    }
}

/// Join of any number of shapes (`Never` for none).
pub fn join_all(shapes: impl IntoIterator<Item = Shape>) -> Shape {
    let mut acc = Shape::Never;
    for s in shapes {
        acc = acc.join(&s);
        if acc == Shape::Dyn {
            break;
        }
    }
    acc
}

/// Join of shapes of the same family.
fn join_same(a: &Shape, b: &Shape) -> Shape {
    match (a, b) {
        (Shape::Bool, Shape::Bool) => Shape::Bool,
        (Shape::Int { lo: l1, hi: h1 }, Shape::Int { lo: l2, hi: h2 }) => Shape::Int { lo: (*l1).min(*l2), hi: (*h1).max(*h2) },
        (Shape::Atom(x), Shape::Atom(y)) => Shape::Atom(merge_atoms(x, y)),
        (Shape::Set { elem: e1, max_card: m1, witness: w1 }, Shape::Set { elem: e2, max_card: m2, witness: w2 }) => {
            set_shape_with_witness(e1.join(e2), (*m1).max(*m2), w1.join(*w2))
        }
        (
            Shape::Fcn { dom: d1, range: r1, witness: w1, key_variants: kv1 },
            Shape::Fcn { dom: d2, range: r2, witness: w2, key_variants: kv2 },
        ) if d1 == d2 => {
            let (dom, key_variants) = join_fcn_domains(d1, kv1, d2, kv2);
            Shape::Fcn { dom, range: Box::new(r1.join(r2)), witness: w1.join(*w2), key_variants }
        }
        (Shape::Fcn { .. } | Shape::Map { .. }, Shape::Fcn { .. } | Shape::Map { .. }) => {
            // Functions with different domains: a map over the union.
            let (k1, r1, m1, w1) = map_view(a);
            let (k2, r2, m2, w2) = map_view(b);
            map_shape(k1.join(&k2), r1.join(&r2), m1.max(m2), w1.join(w2))
        }
        (Shape::Record(x), Shape::Record(y)) => Shape::Record(x.iter().zip(y.iter()).map(|(p, q)| (p.0, p.1.join(&q.1))).collect()),
        (Shape::Tuple(x), Shape::Tuple(y)) if x.len() == y.len() => Shape::Tuple(x.iter().zip(y.iter()).map(|(p, q)| p.join(q)).collect()),
        _ => {
            // Tuple/Seq of different lengths: a sequence.
            let (e1, l1) = seq_view(a);
            let (e2, l2) = seq_view(b);
            Shape::Seq { elem: Box::new(e1.join(&e2)), max_len: l1.max(l2) }
        }
    }
}

fn is_seq_like(s: &Shape) -> bool {
    matches!(s, Shape::Tuple(_) | Shape::Seq { .. })
}

/// Join of tuple and sequence shapes (the seq-like arms of a union): one
/// `Tuple` if all have the same length; tuple arms discriminated by length
/// (sorted by length, i.e. in TLC order) if the values look like
/// alternatives with positional types rather than a sequence (see
/// `tuple_alternatives`); otherwise one `Seq`.
fn join_seq_like(shapes: Vec<Shape>) -> Vec<Shape> {
    let mut by_len: Vec<Shape> = Vec::new();
    let mut seq = false;
    for s in &shapes {
        match s {
            Shape::Tuple(es) => match by_len.iter_mut().find(|t| matches!(t, Shape::Tuple(x) if x.len() == es.len())) {
                Some(t) => *t = join_same(t, s),
                None => by_len.push(s.clone()),
            },
            _ => seq = true,
        }
    }
    if !seq && (by_len.len() == 1 || tuple_alternatives(&by_len)) {
        by_len.sort_by_key(|t| match t {
            Shape::Tuple(es) => es.len(),
            _ => unreachable!(),
        });
        return by_len;
    }
    let mut it = shapes.into_iter();
    let first = it.next().expect("seq-like shapes");
    vec![it.fold(first, |acc, s| join_same(&acc, &s))]
}

/// Whether tuples of these (distinct) lengths are kept apart as union arms
/// instead of being joined into a sequence: every non-empty one has
/// components of different families (positional types, like a
/// `<<node, round>>` pair next to an empty `<<>>` default), and there are
/// few of them. A sequence that grows element by element passes through
/// length 1, whose tuple is never mixed, so such values stay a `Seq`.
fn tuple_alternatives(tuples: &[Shape]) -> bool {
    tuples.len() <= MAX_TUPLE_ARMS
        && tuples.iter().all(|t| match t {
            Shape::Tuple(es) => es.is_empty() || es.windows(2).any(|w| !same_family(&w[0], &w[1])),
            _ => false,
        })
}

/// Key, range, max cardinality and witness of a function or map shape.
fn map_view(s: &Shape) -> (Shape, Shape, usize, FcnWitness) {
    match s {
        Shape::Fcn { dom, range, witness, key_variants } => (
            join_all(dom.iter().chain(key_variants.iter().flat_map(|(_, vs)| vs.iter())).map(Shape::of)),
            (**range).clone(),
            dom.len(),
            *witness,
        ),
        Shape::Map { key, range, max_card, witness } => ((**key).clone(), (**range).clone(), *max_card, *witness),
        _ => unreachable!("map_view on {s:?}"),
    }
}

/// Merge two TLA+-equal fixed domains (`d1 == d2`), recording per-position
/// exact key variants whenever two keys are TLA+-equal but differ in
/// construction representation (e.g. `<<0>>` vs `[i \in {1} |-> 0]`).
/// Commutative, associative, and idempotent.
fn join_fcn_domains(
    d1: &Arc<[Value]>,
    kv1: &Arc<[(usize, Arc<[Value]>)]>,
    d2: &Arc<[Value]>,
    kv2: &Arc<[(usize, Arc<[Value]>)]>,
) -> (Arc<[Value]>, Arc<[(usize, Arc<[Value]>)]>) {
    if fcn_dom_exact_eq(d1, kv1, d2, kv2) {
        return (d1.clone(), kv1.clone());
    }
    let mut new_dom = Vec::with_capacity(d1.len());
    let mut new_kv: Vec<(usize, Arc<[Value]>)> = Vec::new();
    let (mut i1, mut i2) = (0usize, 0usize);
    for pos in 0..d1.len() {
        let s1: &[Value] = match kv1.get(i1) {
            Some((p, vs)) if *p == pos => {
                i1 += 1;
                vs
            }
            _ => std::slice::from_ref(&d1[pos]),
        };
        let s2: &[Value] = match kv2.get(i2) {
            Some((p, vs)) if *p == pos => {
                i2 += 1;
                vs
            }
            _ => std::slice::from_ref(&d2[pos]),
        };
        if s1.len() == 1 && s2.len() == 1 && s1[0].exact_eq(&s2[0]) {
            new_dom.push(s1[0].clone());
            continue;
        }
        if values_exact_eq(s1, s2) {
            new_dom.push(s1[0].clone());
            new_kv.push((pos, kv1[i1 - 1].1.clone()));
            continue;
        }
        let mut variants: Vec<Value> = Vec::with_capacity(s1.len() + s2.len());
        variants.extend(s1.iter().cloned());
        variants.extend(s2.iter().cloned());
        variants.sort_by(Value::exact_cmp);
        variants.dedup_by(|a, b| a.exact_eq(b));
        new_dom.push(variants[0].clone());
        if variants.len() >= 2 {
            new_kv.push((pos, Arc::from(variants)));
        }
    }
    (Arc::from(new_dom), Arc::from(new_kv))
}

/// Whether a value of the tuple / sequence or record shape `a` can equal
/// a value of the function or map shape `b`: a function built over an
/// enumerated domain (`Value::Fcn`) is equal to the tuple / record with the
/// same pairs. Such shapes must not become separate union arms (equal values
/// would get different encodings, hence different fingerprints).
fn equal_values_possible(a: &Shape, b: &Shape) -> bool {
    match (a, b) {
        // In TLA+, `[k \in {} |-> v]` equals `<<>>`, so any `Map` shares the
        // empty value `<<>>` with `Seq` and empty `Tuple`.
        (Shape::Seq { .. }, Shape::Map { .. }) | (Shape::Map { .. }, Shape::Seq { .. }) => return true,
        (Shape::Tuple(es), Shape::Map { .. }) | (Shape::Map { .. }, Shape::Tuple(es)) if es.is_empty() => return true,
        _ => {}
    }
    let (has_int, has_str) = match b {
        Shape::Fcn { dom, .. } => match dom.first() {
            None => return is_seq_like(a),
            Some(Value::Int(_)) => (true, false),
            Some(Value::Str(_)) => (false, true),
            _ => return false,
        },
        Shape::Map { key, .. } => {
            let mut int = false;
            let mut str_k = false;
            for arm in arms_of(key) {
                match arm {
                    Shape::Int { .. } => int = true,
                    Shape::Atom(u) if u.iter().any(|k| matches!(k, Value::Str(_))) => str_k = true,
                    _ => {}
                }
            }
            (int, str_k)
        }
        _ => return false,
    };
    match a {
        Shape::Tuple(_) | Shape::Seq { .. } => has_int,
        Shape::Record(_) => has_str,
        _ => false,
    }
}

/// Key, range, max cardinality and witness of a tuple, sequence, record,
/// function or map shape seen as a map.
fn fcn_view(s: &Shape) -> (Shape, Shape, usize, FcnWitness) {
    match s {
        Shape::Record(fs) => (
            join_all(fs.iter().map(|(k, _)| Shape::of(&Value::Str(*k)))),
            join_all(fs.iter().map(|(_, f)| f.clone())),
            fs.len(),
            FcnWitness::Dynamic,
        ),
        Shape::Tuple(_) | Shape::Seq { .. } => {
            let (e, n) = seq_view(s);
            (if n == 0 { Shape::Never } else { Shape::Int { lo: 1, hi: n as i64 } }, e, n, FcnWitness::Interval)
        }
        _ => map_view(s),
    }
}

/// Merge union arms that can hold equal values (`equal_values_possible`)
/// into one function or map; false if that has no compact encoding (the join
/// is then `Dyn`).
fn merge_equal_arms(arms: &mut Vec<Shape>) -> bool {
    loop {
        let pair =
            (0..arms.len()).find_map(|i| (0..arms.len()).find(|&j| j != i && equal_values_possible(&arms[i], &arms[j])).map(|j| (i, j)));
        let Some((i, j)) = pair else { return true };
        let (k1, r1, m1, w1) = fcn_view(&arms[i]);
        let (k2, r2, m2, w2) = fcn_view(&arms[j]);
        let merged = match map_shape(k1.join(&k2), r1.join(&r2), m1.max(m2), w1.join(w2)) {
            Shape::Dyn => match (&arms[i], &arms[j]) {
                (Shape::Record(fs), Shape::Fcn { dom, range, .. }) | (Shape::Fcn { dom, range, .. }, Shape::Record(fs))
                    if fcn_dom_matches_record(dom, fs) =>
                {
                    let rr = join_all(fs.iter().map(|(_, f)| f.clone())).join(range);
                    Shape::Fcn { dom: dom.clone(), range: Box::new(rr), witness: FcnWitness::Dynamic, key_variants: Arc::from([]) }
                }
                (Shape::Tuple(es), Shape::Fcn { dom, range, .. }) | (Shape::Fcn { dom, range, .. }, Shape::Tuple(es))
                    if fcn_dom_matches_tuple(dom, es.len()) =>
                {
                    let rr = join_all(es.iter().cloned()).join(range);
                    Shape::Fcn { dom: dom.clone(), range: Box::new(rr), witness: FcnWitness::Dynamic, key_variants: Arc::from([]) }
                }
                _ => return false,
            },
            m => m,
        };
        let (lo, hi) = (i.min(j), i.max(j));
        arms.remove(hi);
        arms[lo] = merged;
        // (A function/map may now be joined with another arm of the same family.)
        if let Some(k) = (0..arms.len()).find(|&k| k != lo && same_family(&arms[k], &arms[lo])) {
            let j = join_same(&arms[k], &arms[lo]);
            if j == Shape::Dyn {
                return false;
            }
            let (lo2, hi2) = (k.min(lo), k.max(lo));
            arms.remove(hi2);
            arms[lo2] = j;
        }
    }
}

/// Element shape and maximal length of a tuple or sequence shape.
fn seq_view(s: &Shape) -> (Shape, usize) {
    match s {
        Shape::Tuple(es) => (join_all(es.iter().cloned()), es.len()),
        Shape::Seq { elem, max_len } => ((**elem).clone(), *max_len),
        _ => unreachable!("seq_view on {s:?}"),
    }
}

fn merge_atoms(x: &Arc<[Value]>, y: &Arc<[Value]>) -> Arc<[Value]> {
    if y.iter().all(|v| x.binary_search(v).is_ok()) {
        return x.clone();
    }
    if x.iter().all(|v| y.binary_search(v).is_ok()) {
        return y.clone();
    }
    let mut out: Vec<Value> = Vec::with_capacity(x.len() + y.len());
    let (mut i, mut j) = (0, 0);
    while i < x.len() && j < y.len() {
        match x[i].cmp(&y[j]) {
            std::cmp::Ordering::Less => {
                out.push(x[i].clone());
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(y[j].clone());
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                out.push(x[i].clone());
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&x[i..]);
    out.extend_from_slice(&y[j..]);
    Arc::from(out)
}

fn arms_of(s: &Shape) -> &[Shape] {
    match s {
        Shape::Union(arms) => arms,
        _ => std::slice::from_ref(s),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_fcn_union_canonicality() {
        let atom_map = Shape::Map {
            key: Box::new(Shape::Atom(Arc::from([Value::Str(Sym::new("a"))]))),
            range: Box::new(Shape::Int { lo: 1, hi: 2 }),
            max_card: 1,
            witness: FcnWitness::Enumerated,
        };
        let atom_map_dyn = Shape::Map {
            key: Box::new(Shape::Atom(Arc::from([Value::Str(Sym::new("a"))]))),
            range: Box::new(Shape::Int { lo: 1, hi: 2 }),
            max_card: 1,
            witness: FcnWitness::Dynamic,
        };
        let seq = Shape::Seq { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_len: 2 };
        let empty_tuple = Shape::Tuple(Arc::from([]));
        let one_tuple = Shape::Tuple(Arc::from([Shape::Int { lo: 1, hi: 2 }]));

        // `Map` and `Seq` both admit `<<>>`, so joining an Atom-keyed `Map`
        // with `Seq` must widen to `Dyn` rather than forming a non-canonical `Union`.
        assert_eq!(atom_map.join(&seq), Shape::Dyn);
        assert_eq!(seq.join(&atom_map), Shape::Dyn);

        // `Tuple([])` is absorbed into `Map` with a dynamic witness (so `<<>>`
        // and `[k \in {} |-> e]` keep their witnesses while sharing one shape).
        assert_eq!(atom_map.join(&empty_tuple), atom_map_dyn);
        assert_eq!(empty_tuple.join(&atom_map), atom_map_dyn);

        // Through `merge_equal_arms` inside a multi-arm `Union`:
        let bool_or_map = Shape::Bool.join(&atom_map);
        let bool_or_map_dyn = Shape::Bool.join(&atom_map_dyn);
        assert_eq!(bool_or_map.join(&seq), Shape::Dyn);
        assert_eq!(bool_or_map.join(&empty_tuple), bool_or_map_dyn);

        // A non-empty `Tuple` cannot hold `<<>>` and has Int keys, so it stays
        // a disjoint `Union` arm with an Atom-keyed `Map`.
        assert!(matches!(atom_map.join(&one_tuple), Shape::Union(arms) if arms.len() == 2));
    }

    #[test]
    fn equal_payload_different_witness_preserved_in_join() {
        use std::collections::hash_map::DefaultHasher;
        use std::hash::{Hash, Hasher};
        use tlx_value::FcnDom;

        let hash_of = |s: &Shape| {
            let mut h = DefaultHasher::new();
            s.hash(&mut h);
            h.finish()
        };

        // 1. Tuple `<<1, 2>>` and equal enumerated function `[i \in {1, 2} |-> i]`
        //    join to a fixed-domain `Fcn` with `FcnWitness::Dynamic`, accepting both.
        let tup = Value::tuple(vec![Value::Int(1), Value::Int(2)]);
        let enum_fcn = Value::fcn_with_dom(vec![(Value::Int(1), Value::Int(1)), (Value::Int(2), Value::Int(2))], FcnDom::Enumerated);
        assert_eq!(tup, enum_fcn);
        let s_tup = Shape::of(&tup);
        let s_enum = Shape::of(&enum_fcn);
        let joined = s_tup.join(&s_enum);
        assert_eq!(joined, s_enum.join(&s_tup));
        assert!(matches!(joined, Shape::Fcn { witness: FcnWitness::Dynamic, .. }));
        assert!(joined.has_dynamic_witness());
        assert!(joined.contains(&tup));
        assert!(joined.contains(&enum_fcn));
        assert!(!s_enum.contains(&tup));

        // 2. Record `[a |-> 1]` and equal enumerated function `[k \in {"a"} |-> 1]`
        //    merge instead of forming two equal-value union arms.
        let rec = Value::record(vec![(Sym::new("a"), Value::Int(1))]);
        let enum_rec = Value::fcn_with_dom(vec![(Value::str("a"), Value::Int(1))], FcnDom::Enumerated);
        let r_joined = Shape::of(&rec).join(&Shape::of(&enum_rec));
        assert_eq!(r_joined, Shape::of(&enum_rec).join(&Shape::of(&rec)));
        assert!(!matches!(r_joined, Shape::Union(_)));
        assert!(r_joined.has_dynamic_witness());
        assert!(r_joined.contains(&rec));
        assert!(r_joined.contains(&enum_rec));

        // 3. TLA+-equal domain keys with different construction representations
        //    (`<<0>>` vs `[i \in {1} |-> 0]`) preserve both exact key variants.
        let k_tup = Value::tuple(vec![Value::Int(0)]);
        let k_fcn = Value::fcn_with_dom(vec![(Value::Int(1), Value::Int(0))], FcnDom::Enumerated);
        assert_eq!(k_tup, k_fcn);
        assert!(!k_tup.exact_eq(&k_fcn));
        let f1 = Value::fcn_with_dom(vec![(k_tup.clone(), Value::Int(1))], FcnDom::Enumerated);
        let f2 = Value::fcn_with_dom(vec![(k_fcn.clone(), Value::Int(1))], FcnDom::Enumerated);
        let sf1 = Shape::of(&f1);
        let sf2 = Shape::of(&f2);
        assert_ne!(sf1, sf2);
        let sf_join = sf1.join(&sf2);
        assert_eq!(sf_join, sf2.join(&sf1));
        assert_eq!(sf_join.join(&sf1), sf_join);
        assert_eq!(hash_of(&sf_join), hash_of(&sf2.join(&sf1)));
        assert!(sf_join.has_dynamic_witness());
        match &sf_join {
            Shape::Fcn { key_variants, .. } => {
                assert_eq!(key_variants.len(), 1);
                assert_eq!(key_variants[0].0, 0);
                assert_eq!(key_variants[0].1.len(), 2);
            }
            other => panic!("expected Fcn with key_variants, got {other:?}"),
        }
        assert!(sf_join.contains(&f1));
        assert!(sf_join.contains(&f2));
        assert!(!sf1.contains(&f2));

        // 4. Interval `1..3` and equal enumerated set `{1, 2, 3}` join to `SetWitness::Dynamic`.
        let iv = Value::Interval(1, 3);
        let es = Value::Set(Arc::from([Value::Int(1), Value::Int(2), Value::Int(3)]));
        let set_join = Shape::of(&iv).join(&Shape::of(&es));
        assert_eq!(set_join, Shape::of(&es).join(&Shape::of(&iv)));
        assert!(matches!(set_join, Shape::Set { witness: super::super::SetWitness::Dynamic, .. }));
        assert!(set_join.contains(&iv));
        assert!(set_join.contains(&es));
    }
}
