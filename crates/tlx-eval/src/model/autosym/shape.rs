//! Shapes: an over-approximation of the values an expression can take,
//! recording where elements of the candidate sets may occur.
//!
//! A shape is a union of kinds (scalar, set, function, record, tuple,
//! operator, or "any value"), each with the shapes of its parts. The mask
//! of a part is the set of candidate sets (bit `i`: candidate `i`) whose
//! elements it may contain. Shapes form a lattice: `Sh::default()` (no
//! value) is the least element, `join` the least upper bound. Every shape
//! is finite: `limit` cuts it at a depth, replacing deeper parts by "any
//! value" with their mask.

use std::collections::{BTreeMap, BTreeSet};
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::Arc;

use tlx_sema::builtins::Builtin;
use tlx_sema::hir::{DefId, Expr, ExprKind, LocalId};
use tlx_sema::optimize::{IntLeafCollector, PosStep};
use tlx_value::{LazySet, ScalarsetLayout, Sym, SymAtom, Value};

/// Candidate sets, one bit each.
pub(super) type Mask = u64;

/// Every candidate set.
pub(super) const ALL: Mask = Mask::MAX;

/// The values an expression may take (`None`: none, the least shape).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct Sh(Option<Rc<Node>>);

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Node {
    /// Any value at all, with elements of at most these candidate sets.
    any: Option<Mask>,
    /// A Boolean, integer, string or model value, possibly an element of
    /// these candidate sets.
    scalar: Option<Mask>,
    /// True if this shape may hold a plain (non-scalarset) integer value.
    plain_int: bool,
    /// A set with elements of this shape (`Some(Sh::default())`: empty).
    set: Option<Sh>,
    /// A function: the shapes of its domain elements and of its values.
    fcn: Option<(Sh, Sh)>,
    /// A record, by field.
    rec: Option<BTreeMap<Arc<str>, Sh>>,
    /// A tuple of this many components.
    tup: Option<Vec<Sh>>,
    /// An operator (an argument of a higher-order operator).
    ops: Vec<OpVal>,
}

/// An operator passed as an argument.
#[derive(Clone, Debug)]
pub(super) enum OpVal {
    Def(DefId),
    Builtin(Builtin),
    /// `LAMBDA params : body` (the expression itself).
    Lambda(Expr),
}

impl OpVal {
    fn key(&self) -> (u8, usize) {
        match self {
            OpVal::Def(d) => (0, d.idx()),
            OpVal::Builtin(b) => (1, *b as usize),
            OpVal::Lambda(e) => (2, Arc::as_ptr(&e.kind) as *const () as usize),
        }
    }
}

impl PartialEq for OpVal {
    fn eq(&self, o: &OpVal) -> bool {
        self.key() == o.key()
    }
}

impl Eq for OpVal {}

impl Hash for OpVal {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.key().hash(h)
    }
}

/// Tuples of more components are taken as functions (sequences).
const MAX_TUPLE: usize = 8;

fn join_opt(a: Option<Mask>, b: Option<Mask>) -> Option<Mask> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x | y),
        (x, None) => x,
        (None, y) => y,
    }
}

fn join_sh_opt(a: &Option<Sh>, b: &Option<Sh>) -> Option<Sh> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.join(y)),
        (Some(x), None) | (None, Some(x)) => Some(x.clone()),
        (None, None) => None,
    }
}

impl Sh {
    /// (A node with an "any value" part absorbs the parts it covers, so
    /// that "any value" is the top of the lattice below its mask.)
    fn node(mut n: Node) -> Sh {
        if let Some(m) = n.any {
            let covered = |s: &Sh| s.mask() & !m == 0;
            if n.scalar.is_some_and(|x| x & !m == 0) {
                n.scalar = None;
            }
            if n.set.as_ref().is_some_and(covered) {
                n.set = None;
            }
            if n.fcn.as_ref().is_some_and(|(d, r)| covered(d) && covered(r)) {
                n.fcn = None;
            }
            if n.rec.as_ref().is_some_and(|fs| fs.values().all(covered)) {
                n.rec = None;
            }
            if n.tup.as_ref().is_some_and(|ts| ts.iter().all(covered)) {
                n.tup = None;
            }
        }
        Sh(Some(Rc::new(n)))
    }

    pub(super) fn any(m: Mask) -> Sh {
        Sh::node(Node { any: Some(m), ..Node::default() })
    }

    pub(super) fn scalar(m: Mask) -> Sh {
        Sh::node(Node { scalar: Some(m), ..Node::default() })
    }

    /// A Boolean or non-integer plain scalar.
    pub(super) fn plain() -> Sh {
        Sh::scalar(0)
    }

    /// A plain (non-scalarset) integer value.
    pub(super) fn plain_int() -> Sh {
        Sh::node(Node { scalar: Some(0), plain_int: true, ..Node::default() })
    }

    pub(super) fn set(elems: Sh) -> Sh {
        Sh::node(Node { set: Some(elems), ..Node::default() })
    }

    pub(super) fn fcn(dom: Sh, range: Sh) -> Sh {
        Sh::node(Node { fcn: Some((dom, range)), ..Node::default() })
    }

    /// A sequence with elements of this shape (domain `1..n` is plain integers).
    pub(super) fn seq(elems: Sh) -> Sh {
        Sh::fcn(Sh::plain_int(), elems)
    }

    pub(super) fn rec(fields: BTreeMap<Arc<str>, Sh>) -> Sh {
        Sh::node(Node { rec: Some(fields), ..Node::default() })
    }

    pub(super) fn tup(es: Vec<Sh>) -> Sh {
        if es.len() > MAX_TUPLE {
            let all = es.iter().fold(Sh::default(), |a, e| a.join(e));
            return Sh::seq(all);
        }
        Sh::node(Node { tup: Some(es), ..Node::default() })
    }

    pub(super) fn op(o: OpVal) -> Sh {
        Sh::node(Node { ops: vec![o], ..Node::default() })
    }

    pub(super) fn join(&self, o: &Sh) -> Sh {
        let (a, b) = match (&self.0, &o.0) {
            (None, _) => return o.clone(),
            (_, None) => return self.clone(),
            (Some(a), Some(b)) if Rc::ptr_eq(a, b) || a == b => return self.clone(),
            (Some(a), Some(b)) => (a, b),
        };
        let mut n = Node {
            any: join_opt(a.any, b.any),
            scalar: join_opt(a.scalar, b.scalar),
            plain_int: a.plain_int || b.plain_int,
            set: join_sh_opt(&a.set, &b.set),
            fcn: match (&a.fcn, &b.fcn) {
                (Some((d, r)), Some((e, s))) => Some((d.join(e), r.join(s))),
                (Some(x), None) | (None, Some(x)) => Some(x.clone()),
                (None, None) => None,
            },
            rec: match (&a.rec, &b.rec) {
                (Some(x), Some(y)) => {
                    let mut m = x.clone();
                    for (k, v) in y {
                        let e = m.entry(k.clone()).or_default();
                        *e = e.join(v);
                    }
                    Some(m)
                }
                (Some(x), None) | (None, Some(x)) => Some(x.clone()),
                (None, None) => None,
            },
            tup: None,
            ops: a.ops.clone(),
        };
        for op in &b.ops {
            if !n.ops.contains(op) {
                n.ops.push(op.clone());
            }
        }
        // (Tuples of different lengths are joined by position: component i
        // of either.)
        match (&a.tup, &b.tup) {
            (Some(x), Some(y)) => {
                let at = |t: &[Sh], i: usize| t.get(i).cloned().unwrap_or_default();
                n.tup = Some((0..x.len().max(y.len())).map(|i| at(x, i).join(&at(y, i))).collect());
            }
            (Some(x), None) | (None, Some(x)) => n.tup = Some(x.clone()),
            (None, None) => {}
        }
        Sh::node(n)
    }

    /// Every candidate set whose elements may occur in a value of this
    /// shape (operators passed as arguments do not count: they are not
    /// values).
    pub(super) fn mask(&self) -> Mask {
        let Some(n) = &self.0 else { return 0 };
        let mut m = n.any.unwrap_or(0) | n.scalar.unwrap_or(0);
        if let Some(s) = &n.set {
            m |= s.mask();
        }
        if let Some((d, r)) = &n.fcn {
            m |= d.mask() | r.mask();
        }
        if let Some(fs) = &n.rec {
            m |= fs.values().fold(0, |a, f| a | f.mask());
        }
        if let Some(ts) = &n.tup {
            m |= ts.iter().fold(0, |a, t| a | t.mask());
        }
        m
    }

    /// The "any value" part, as a shape (default: none).
    fn any_part(&self) -> Sh {
        match self.0.as_ref().and_then(|n| n.any) {
            Some(m) => Sh::any(m),
            None => Sh::default(),
        }
    }

    /// Whether a value of this shape may be a scalar (including via `any`
    /// widening, preserving lattice monotonicity).
    pub(super) fn may_be_scalar(&self) -> bool {
        self.0.as_ref().is_some_and(|n| n.scalar.is_some() || n.any.is_some())
    }

    /// Candidate sets whose scalar elements a value of this shape may hold
    /// (including via `any` widening).
    pub(super) fn scalar_mask(&self) -> Mask {
        self.0.as_ref().map_or(0, |n| n.scalar.unwrap_or(0) | n.any.unwrap_or(0))
    }

    /// Whether a value of this shape may be a plain (non-scalarset) integer.
    pub(super) fn may_be_plain_int(&self) -> bool {
        self.0.as_ref().is_some_and(|n| n.plain_int || n.any.is_some())
    }

    /// Return the bitmask of `Int` scalarset candidates violated when comparing
    /// or joining `self` with `other` (cross-sort mixing with plain integers,
    /// non-`Int` scalars, or another `Int` scalarset sort), recursing through
    /// matching container positions.
    pub(super) fn int_compat_conflict(&self, other: &Sh, int_mask: Mask) -> Mask {
        if int_mask == 0 {
            return 0;
        }
        let (Some(a), Some(b)) = (&self.0, &other.0) else { return 0 };
        let mut bad: Mask = 0;
        let ia = self.scalar_mask() & int_mask;
        let ib = other.scalar_mask() & int_mask;
        if ia != 0 && other.may_be_plain_int() {
            bad |= ia;
        }
        if ib != 0 && self.may_be_plain_int() {
            bad |= ib;
        }
        let both = ia | ib;
        if both.count_ones() > 1 {
            bad |= both;
        }
        if ia != 0 && (other.scalar_mask() & !int_mask) != 0 {
            bad |= ia;
        }
        if ib != 0 && (self.scalar_mask() & !int_mask) != 0 {
            bad |= ib;
        }
        if let (Some(sa), Some(sb)) = (&a.set, &b.set) {
            bad |= sa.int_compat_conflict(sb, int_mask);
        }
        if let (Some((da, ra)), Some((db, rb))) = (&a.fcn, &b.fcn) {
            bad |= da.int_compat_conflict(db, int_mask) | ra.int_compat_conflict(rb, int_mask);
        }
        if let (Some(ra), Some(rb)) = (&a.rec, &b.rec) {
            for (k, va) in ra {
                if let Some(vb) = rb.get(k) {
                    bad |= va.int_compat_conflict(vb, int_mask);
                }
            }
        }
        if let (Some(ta), Some(tb)) = (&a.tup, &b.tup) {
            for (xa, xb) in ta.iter().zip(tb.iter()) {
                bad |= xa.int_compat_conflict(xb, int_mask);
            }
        }
        bad
    }

    /// Return the bitmask of `Int` scalarset candidates that conflict within
    /// `self` itself (e.g. a variable assigned both an `IntKey` and a `PlainInt`
    /// or two distinct `IntKey` sorts).
    pub(super) fn int_self_conflict(&self, int_mask: Mask) -> Mask {
        if int_mask == 0 {
            return 0;
        }
        let Some(n) = &self.0 else { return 0 };
        let mut bad: Mask = 0;
        let im = self.scalar_mask() & int_mask;
        if im != 0 && (n.plain_int || n.any.is_some() || im.count_ones() > 1 || (self.scalar_mask() & !int_mask) != 0) {
            bad |= im;
        }
        if let Some(s) = &n.set {
            bad |= s.int_self_conflict(int_mask);
        }
        if let Some((d, r)) = &n.fcn {
            bad |= d.int_self_conflict(int_mask) | r.int_self_conflict(int_mask);
        }
        if let Some(fs) = &n.rec {
            for f in fs.values() {
                bad |= f.int_self_conflict(int_mask);
            }
        }
        if let Some(ts) = &n.tup {
            for t in ts {
                bad |= t.int_self_conflict(int_mask);
            }
        }
        bad
    }

    /// The scalar part (strings and sequences share `\o`, `Tail`, ...).
    pub(super) fn scalar_part(&self) -> Sh {
        if self.may_be_scalar() {
            Sh::scalar(self.scalar_mask())
        } else {
            Sh::default()
        }
    }

    /// The elements, used as a set.
    pub(super) fn elems(&self) -> Sh {
        let Some(n) = &self.0 else { return Sh::default() };
        let s = n.set.clone().unwrap_or_default();
        s.join(&self.any_part())
    }

    /// The domain elements, used as a function.
    pub(super) fn dom(&self) -> Sh {
        let Some(n) = &self.0 else { return Sh::default() };
        let mut d = self.any_part();
        if let Some((x, _)) = &n.fcn {
            d = d.join(x);
        }
        if n.rec.is_some() {
            d = d.join(&Sh::plain());
        }
        if n.tup.is_some() {
            d = d.join(&Sh::plain_int());
        }
        d
    }

    /// The values, used as a function (all of them).
    pub(super) fn range(&self) -> Sh {
        let Some(n) = &self.0 else { return Sh::default() };
        let mut r = self.any_part();
        if let Some((_, x)) = &n.fcn {
            r = r.join(x);
        }
        if let Some(fs) = &n.rec {
            r = fs.values().fold(r, |a, f| a.join(f));
        }
        if let Some(ts) = &n.tup {
            r = ts.iter().fold(r, |a, t| a.join(t));
        }
        r
    }

    /// The value of field `f`.
    pub(super) fn field(&self, f: &str) -> Sh {
        let Some(n) = &self.0 else { return Sh::default() };
        let mut r = self.any_part();
        if let Some((_, x)) = &n.fcn {
            r = r.join(x);
        }
        if let Some(fs) = &n.rec {
            if let Some(x) = fs.get(f) {
                r = r.join(x);
            }
        }
        r
    }

    /// The value at index `i` (1-based) of a tuple, or of any function.
    pub(super) fn index(&self, i: i128) -> Sh {
        let Some(n) = &self.0 else { return Sh::default() };
        let mut r = self.any_part();
        if let Some((_, x)) = &n.fcn {
            r = r.join(x);
        }
        if let Some(ts) = &n.tup {
            if i >= 1 && (i as usize) <= ts.len() {
                r = r.join(&ts[i as usize - 1]);
            }
        }
        r
    }

    /// The value at a key of this shape (`key`: a literal key, if known).
    pub(super) fn apply(&self, key: Option<&Lit>) -> Sh {
        match key {
            Some(Lit::Str(f)) => self.field(f),
            Some(Lit::Int(i)) => self.index(*i),
            None => self.range(),
        }
    }

    /// This shape with the value at `key` (of shape `k`) replaced by
    /// one of shape `v` (EXCEPT), joined with the original.
    pub(super) fn with_entry(&self, k: &Sh, key: Option<&Lit>, v: &Sh) -> Sh {
        let Some(n) = &self.0 else { return Sh::default() };
        let mut out = (**n).clone();
        if let Some(m) = out.any.as_mut() {
            *m |= v.mask();
        }
        if let Some((d, r)) = out.fcn.as_mut() {
            *d = d.join(k);
            *r = r.join(v);
        }
        if let Some(fs) = out.rec.as_mut() {
            match key {
                Some(Lit::Str(f)) => {
                    if let Some(x) = fs.get_mut(&**f) {
                        *x = x.join(v);
                    }
                }
                _ => fs.values_mut().for_each(|x| *x = x.join(v)),
            }
        }
        if let Some(ts) = out.tup.as_mut() {
            match key {
                Some(Lit::Int(i)) if *i >= 1 && (*i as usize) <= ts.len() => {
                    let x = &mut ts[*i as usize - 1];
                    *x = x.join(v);
                }
                _ => ts.iter_mut().for_each(|x| *x = x.join(v)),
            }
        }
        Sh::node(out)
    }

    /// The operators of this shape.
    pub(super) fn ops(&self) -> Vec<OpVal> {
        self.0.as_ref().map(|n| n.ops.clone()).unwrap_or_default()
    }

    /// This shape cut at `depth`: deeper parts become "any value" with
    /// their mask (so that every chain of joins is finite).
    pub(super) fn limit(&self, depth: usize) -> Sh {
        let Some(n) = &self.0 else { return Sh::default() };
        let has_parts = n.set.is_some() || n.fcn.is_some() || n.rec.is_some() || n.tup.is_some();
        if depth == 0 && has_parts {
            return Sh::node(Node { any: Some(self.mask()), ops: n.ops.clone(), ..Node::default() });
        }
        if !has_parts {
            return self.clone();
        }
        let d = depth.saturating_sub(1);
        Sh::node(Node {
            any: n.any,
            scalar: n.scalar,
            plain_int: n.plain_int,
            set: n.set.as_ref().map(|s| s.limit(d)),
            fcn: n.fcn.as_ref().map(|(x, y)| (x.limit(d), y.limit(d))),
            rec: n.rec.as_ref().map(|fs| fs.iter().map(|(k, v)| (k.clone(), v.limit(d))).collect()),
            tup: n.tup.as_ref().map(|ts| ts.iter().map(|t| t.limit(d)).collect()),
            ops: n.ops.clone(),
        })
    }

    /// Whether every value of `self` is a value of `o` (for fixpoints: a
    /// sufficient test, joining and comparing).
    pub(super) fn le(&self, o: &Sh) -> bool {
        &o.join(self) == o
    }
}

/// A literal key: a string (field) or an integer (index).
#[derive(Clone, Debug)]
pub(super) enum Lit {
    Str(Arc<str>),
    Int(i128),
}

impl Lit {
    pub(super) fn of(e: &Expr) -> Option<Lit> {
        match &*e.kind {
            ExprKind::Str(s) => Some(Lit::Str(s.clone())),
            ExprKind::Num(n) => Some(Lit::Int(*n)),
            _ => None,
        }
    }
}

/// The shape of a value: `None` if it cannot be told without enumerating
/// a set the evaluator defines (a filter of an infinite set) or a
/// function over a lazy domain.
pub(super) fn of_value(v: &Value, mask_of: &dyn Fn(SymAtom) -> Mask, string_mask: Mask) -> Option<Sh> {
    let join_all = |es: &mut dyn Iterator<Item = &Value>| -> Option<Sh> {
        let mut s = Sh::default();
        for e in es {
            s = s.join(&of_value(e, mask_of, string_mask)?);
        }
        Some(s)
    };
    Some(match v {
        Value::Bool(_) => Sh::plain(),
        Value::Int(_) => Sh::plain_int(),
        Value::Str(s) => Sh::scalar(mask_of(SymAtom::Str(*s))),
        Value::ModelValue(m) => Sh::scalar(mask_of(SymAtom::Model(*m))),
        Value::Interval(..) => Sh::set(Sh::plain_int()),
        Value::Set(es) => Sh::set(join_all(&mut es.iter())?),
        Value::Tuple(es) if es.len() <= MAX_TUPLE => Sh::tup(es.iter().map(|e| of_value(e, mask_of, string_mask)).collect::<Option<_>>()?),
        Value::Tuple(es) => Sh::seq(join_all(&mut es.iter())?),
        Value::Record(fs) => {
            let mut m = BTreeMap::new();
            for (k, x) in fs.iter() {
                m.insert(Arc::from(k.as_str()), of_value(x, mask_of, string_mask)?);
            }
            Sh::rec(m)
        }
        Value::Fcn(ps, _) => Sh::fcn(join_all(&mut ps.iter().map(|(k, _)| k))?, join_all(&mut ps.iter().map(|(_, x)| x))?),
        Value::LazySet(l) => match &**l {
            LazySet::Enum(es) => Sh::set(join_all(&mut es.iter())?),
            LazySet::Subset(x) | LazySet::KSubset(_, x) => Sh::set(Sh::set(of_value(x, mask_of, string_mask)?.elems())),
            LazySet::FcnSet(a, b) => {
                Sh::set(Sh::fcn(of_value(a, mask_of, string_mask)?.elems(), of_value(b, mask_of, string_mask)?.elems()))
            }
            LazySet::Product(vs) => {
                Sh::set(Sh::tup(vs.iter().map(|x| Some(of_value(x, mask_of, string_mask)?.elems())).collect::<Option<_>>()?))
            }
            LazySet::RecordSet(fs) => {
                let mut m = BTreeMap::new();
                for (k, x) in fs {
                    m.insert(Arc::from(k.as_str()), of_value(x, mask_of, string_mask)?.elems());
                }
                Sh::set(Sh::rec(m))
            }
            LazySet::Seq(x) => Sh::set(Sh::seq(of_value(x, mask_of, string_mask)?.elems())),
            LazySet::Union(x) => Sh::set(of_value(x, mask_of, string_mask)?.elems().elems()),
            LazySet::Cup(a, b) => Sh::set(of_value(a, mask_of, string_mask)?.elems().join(&of_value(b, mask_of, string_mask)?.elems())),
            LazySet::Cap(a, _) | LazySet::Diff(a, _) => Sh::set(of_value(a, mask_of, string_mask)?.elems()),
            LazySet::Nat | LazySet::Int => Sh::set(Sh::plain_int()),
            LazySet::StringSet => Sh::set(Sh::scalar(string_mask)),
            LazySet::Any => Sh::set(Sh::any(0)),
            LazySet::Custom(_) => return None,
        },
        Value::LazyFcn(_) => return None,
    })
}

fn small_int_interval(lo: i64, hi: i64) -> Option<(i32, i32)> {
    let lo32 = i32::try_from(lo).ok()?;
    let hi32 = i32::try_from(hi).ok()?;
    if lo32 > hi32 {
        return None;
    }
    let len = i128::from(hi32) - i128::from(lo32) + 1;
    (2..=super::product::MAX_KEYS as i128).contains(&len).then_some((lo32, hi32))
}

fn collect_val_int_leaves(v: &Value, out: &mut IntLeafCollector<Sym>) {
    match v {
        Value::Int(n) => out.record_int(i32::try_from(*n).ok()),
        Value::Interval(lo, hi) => {
            if let Some((lo32, hi32)) = small_int_interval(*lo, *hi) {
                out.with_step(PosStep::SetElem, |c| {
                    for n in lo32..=hi32 {
                        c.record_int(Some(n));
                    }
                });
            } else {
                out.record_non_int();
            }
        }
        Value::Bool(_) | Value::Str(_) | Value::ModelValue(_) | Value::LazySet(_) | Value::LazyFcn(_) => {
            out.record_non_int();
        }
        Value::Set(es) => out.visit_set(es.iter(), collect_val_int_leaves),
        Value::Tuple(es) => out.visit_seq(es.iter(), collect_val_int_leaves),
        Value::Record(fs) => out.visit_record(fs.iter().map(|(k, x)| (*k, x)), collect_val_int_leaves),
        Value::Fcn(ps, _) => {
            out.visit_fn(ps.iter().map(|(k, _)| k), ps.iter().map(|(_, x)| x), collect_val_int_leaves, collect_val_int_leaves);
        }
    }
}

fn of_value_lifted(
    v: &Value,
    path: &mut Vec<PosStep<Sym>>,
    lifts: &BTreeMap<Vec<PosStep<Sym>>, Mask>,
    mask_of: &dyn Fn(SymAtom) -> Mask,
    string_mask: Mask,
) -> Option<(Sh, ScalarsetLayout)> {
    match v {
        Value::Int(_) => {
            if let Some(&bit) = lifts.get(path) {
                Some((Sh::scalar(bit), ScalarsetLayout::IntKey))
            } else {
                Some((Sh::plain_int(), ScalarsetLayout::Plain))
            }
        }
        Value::Bool(_) => Some((Sh::plain(), ScalarsetLayout::Plain)),
        Value::Str(s) => Some((Sh::scalar(mask_of(SymAtom::Str(*s))), ScalarsetLayout::Plain)),
        Value::ModelValue(m) => Some((Sh::scalar(mask_of(SymAtom::Model(*m))), ScalarsetLayout::Plain)),
        Value::Interval(lo, hi) => {
            if small_int_interval(*lo, *hi).is_some() {
                path.push(PosStep::SetElem);
                let lifted = lifts.get(path).copied();
                path.pop();
                if let Some(bit) = lifted {
                    return Some((Sh::set(Sh::scalar(bit)), ScalarsetLayout::Set(Box::new(ScalarsetLayout::IntKey))));
                }
            }
            Some((Sh::set(Sh::plain_int()), ScalarsetLayout::Plain))
        }
        Value::Set(es) => {
            path.push(PosStep::SetElem);
            let mut sh = Sh::default();
            let mut lay = ScalarsetLayout::Plain;
            for e in es.iter() {
                let (es_sh, es_lay) = of_value_lifted(e, path, lifts, mask_of, string_mask)?;
                sh = sh.join(&es_sh);
                if es_lay.has_int_key() {
                    lay = es_lay;
                }
            }
            path.pop();
            let layout = if lay.has_int_key() { ScalarsetLayout::Set(Box::new(lay)) } else { ScalarsetLayout::Plain };
            Some((Sh::set(sh), layout))
        }
        Value::Tuple(es) => {
            let mut shs = Vec::with_capacity(es.len());
            let mut lays = Vec::with_capacity(es.len());
            for (i, e) in es.iter().enumerate() {
                path.push(PosStep::SeqIdx(i));
                let (esh, elay) = of_value_lifted(e, path, lifts, mask_of, string_mask)?;
                path.pop();
                shs.push(esh);
                lays.push(elay);
            }
            let sh = if shs.len() <= MAX_TUPLE { Sh::tup(shs) } else { Sh::seq(shs.into_iter().fold(Sh::default(), |a, b| a.join(&b))) };
            let layout = if lays.iter().any(ScalarsetLayout::has_int_key) {
                ScalarsetLayout::Tuple(lays.into_boxed_slice())
            } else {
                ScalarsetLayout::Plain
            };
            Some((sh, layout))
        }
        Value::Record(fs) => {
            let mut m = BTreeMap::new();
            let mut lays = Vec::with_capacity(fs.len());
            for (k, x) in fs.iter() {
                path.push(PosStep::RecField(*k));
                let (xsh, xlay) = of_value_lifted(x, path, lifts, mask_of, string_mask)?;
                path.pop();
                m.insert(Arc::from(k.as_str()), xsh);
                lays.push((*k, xlay));
            }
            let layout = if lays.iter().any(|(_, l)| l.has_int_key()) {
                ScalarsetLayout::Record(lays.into_boxed_slice())
            } else {
                ScalarsetLayout::Plain
            };
            Some((Sh::rec(m), layout))
        }
        Value::Fcn(ps, _) => {
            let mut dsh = Sh::default();
            let mut dlay = ScalarsetLayout::Plain;
            path.push(PosStep::FnDom);
            for (k, _) in ps.iter() {
                let (ksh, klay) = of_value_lifted(k, path, lifts, mask_of, string_mask)?;
                dsh = dsh.join(&ksh);
                if klay.has_int_key() {
                    dlay = klay;
                }
            }
            path.pop();
            let mut rsh = Sh::default();
            let mut rlay = ScalarsetLayout::Plain;
            path.push(PosStep::FnRange);
            for (_, x) in ps.iter() {
                let (xsh, xlay) = of_value_lifted(x, path, lifts, mask_of, string_mask)?;
                rsh = rsh.join(&xsh);
                if xlay.has_int_key() {
                    rlay = xlay;
                }
            }
            path.pop();
            let layout = if dlay.has_int_key() || rlay.has_int_key() {
                ScalarsetLayout::Func { dom: Box::new(dlay), range: Box::new(rlay) }
            } else {
                ScalarsetLayout::Plain
            };
            Some((Sh::fcn(dsh, rsh), layout))
        }
        Value::LazySet(_) | Value::LazyFcn(_) => of_value(v, mask_of, string_mask).map(|sh| (sh, ScalarsetLayout::Plain)),
    }
}

/// Shape and position-typed `ScalarsetLayout` of a constant value `v`: structural
/// integer leaf positions whose distinct `i32` values match a unique `Int`
/// scalarset candidate set in `int_cands` are lifted to that `Int` scalarset;
/// all other integers remain plain integers.
pub(super) fn of_value_with_ints(
    v: &Value,
    mask_of: &dyn Fn(SymAtom) -> Mask,
    string_mask: Mask,
    int_cands: &[(Mask, BTreeSet<i32>)],
) -> Option<(Sh, ScalarsetLayout)> {
    if int_cands.is_empty() {
        return of_value(v, mask_of, string_mask).map(|sh| (sh, ScalarsetLayout::Plain));
    }
    let mut collector = IntLeafCollector::new();
    collect_val_int_leaves(v, &mut collector);
    let mut lifts: BTreeMap<Vec<PosStep<Sym>>, Mask> = BTreeMap::new();
    for (pos, vals) in collector.into_leaves() {
        let Some(ints) = vals.into_iter().collect::<Option<BTreeSet<i32>>>() else { continue };
        if ints.is_empty() {
            continue;
        }
        let mut matched: Option<Mask> = None;
        let mut ambiguous = false;
        for (bit, cand_set) in int_cands {
            if *cand_set == ints {
                if matched.is_some() {
                    ambiguous = true;
                    break;
                }
                matched = Some(*bit);
            }
        }
        if !ambiguous {
            if let Some(bit) = matched {
                lifts.insert(pos, bit);
            }
        }
    }
    if lifts.is_empty() {
        return of_value(v, mask_of, string_mask).map(|sh| (sh, ScalarsetLayout::Plain));
    }
    of_value_lifted(v, &mut Vec::new(), &lifts, mask_of, string_mask)
}

/// Mask of any `Str` candidate sets whose element name collides with a record
/// or record-set field name inside `v`.
pub(super) fn record_field_mask(v: &Value, mask_of: &dyn Fn(SymAtom) -> Mask) -> Mask {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::ModelValue(_) | Value::Interval(..) => 0,
        Value::Set(es) | Value::Tuple(es) => es.iter().fold(0, |acc, e| acc | record_field_mask(e, mask_of)),
        Value::Record(fs) => fs.iter().fold(0, |acc, (k, x)| acc | mask_of(SymAtom::Str(*k)) | record_field_mask(x, mask_of)),
        Value::Fcn(ps, _) => ps.iter().fold(0, |acc, (k, x)| acc | record_field_mask(k, mask_of) | record_field_mask(x, mask_of)),
        Value::LazySet(l) => match &**l {
            LazySet::Enum(es) | LazySet::Product(es) => es.iter().fold(0, |acc, e| acc | record_field_mask(e, mask_of)),
            LazySet::Subset(x) | LazySet::KSubset(_, x) | LazySet::Seq(x) | LazySet::Union(x) => record_field_mask(x, mask_of),
            LazySet::FcnSet(a, b) | LazySet::Cup(a, b) | LazySet::Cap(a, b) | LazySet::Diff(a, b) => {
                record_field_mask(a, mask_of) | record_field_mask(b, mask_of)
            }
            LazySet::RecordSet(fs) => fs.iter().fold(0, |acc, (k, x)| acc | mask_of(SymAtom::Str(*k)) | record_field_mask(x, mask_of)),
            LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any | LazySet::Custom(_) => 0,
        },
        Value::LazyFcn(_) => 0,
    }
}

/// Whether `v` is fixed by the sort-preserving permutation `image` (which
/// returns `Some(img)` for moved atoms and `None` for fixed atoms), rejecting
/// colliding `Str` record-field names and returning `None` if `v` cannot be
/// checked without enumerating a custom/lazy evaluator value.
pub(super) fn fixed_by_perm(v: &Value, image: &dyn Fn(SymAtom) -> Option<Value>) -> Option<bool> {
    match v {
        Value::LazySet(l) => match &**l {
            LazySet::Enum(es) => {
                if es.iter().any(|e| has_moved_record_field(e, image)) {
                    return Some(false);
                }
                for e in es {
                    let img = match tlx_value::ops::permute_shared(e, &|a| image(a)) {
                        Ok(None) => continue,
                        Ok(Some(w)) => w,
                        Err(_) => return None,
                    };
                    let mut found = false;
                    for other in es {
                        if tlx_value::order::eq_tlc(&img, other).ok()? {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return Some(false);
                    }
                }
                Some(true)
            }
            LazySet::Subset(x) | LazySet::KSubset(_, x) | LazySet::Seq(x) | LazySet::Union(x) => fixed_by_perm(x, image),
            LazySet::FcnSet(x, y) | LazySet::Cup(x, y) | LazySet::Cap(x, y) | LazySet::Diff(x, y) => {
                Some(fixed_by_perm(x, image)? && fixed_by_perm(y, image)?)
            }
            LazySet::Product(vs) => vs.iter().try_fold(true, |acc, x| Some(acc && fixed_by_perm(x, image)?)),
            LazySet::RecordSet(fs) => {
                if fs.iter().any(|(k, _)| image(SymAtom::Str(*k)).is_some()) {
                    return Some(false);
                }
                fs.iter().try_fold(true, |acc, (_, x)| Some(acc && fixed_by_perm(x, image)?))
            }
            LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any => Some(true),
            LazySet::Custom(_) => None,
        },
        Value::LazyFcn(_) => None,
        _ => {
            if has_moved_record_field(v, image) {
                return Some(false);
            }
            match tlx_value::ops::permute_shared(v, &|a| image(a)) {
                Ok(None) => Some(true),
                Ok(Some(w)) => Some(w == *v),
                Err(_) => None,
            }
        }
    }
}

/// Whether `v` is fixed by the sort-preserving permutation `image`, permuting
/// `Value::Int` ONLY at `ScalarsetLayout::IntKey` positions of `layout`.
pub(super) fn fixed_by_perm_with_layout(v: &Value, layout: &ScalarsetLayout, image: &dyn Fn(SymAtom) -> Option<Value>) -> Option<bool> {
    if !layout.has_int_key() {
        return fixed_by_perm(v, image);
    }
    match v {
        Value::LazySet(_) | Value::LazyFcn(_) => fixed_by_perm(v, image),
        _ => {
            if has_moved_record_field(v, image) {
                return Some(false);
            }
            match tlx_value::ops::permute_shared_with_layout(v, layout, &|a| image(a)) {
                Ok(None) => Some(true),
                Ok(Some(w)) => Some(w == *v),
                Err(_) => None,
            }
        }
    }
}

/// Whether the transposition of the atoms `a` and `b` maps `v` (with `layout`)
/// to itself; `None` if that cannot be told without enumerating a lazy value.
pub(super) fn fixed_by_with_layout(v: &Value, layout: &ScalarsetLayout, a: SymAtom, b: SymAtom) -> Option<bool> {
    if !mentions_with_layout(v, layout, a) && !mentions_with_layout(v, layout, b) {
        return Some(true);
    }
    let image = |atom: SymAtom| {
        if atom == a {
            Some(b.to_value())
        } else if atom == b {
            Some(a.to_value())
        } else {
            None
        }
    };
    fixed_by_perm_with_layout(v, layout, &image)
}

#[cfg(test)]
pub(super) fn fixed_by(v: &Value, a: SymAtom, b: SymAtom) -> Option<bool> {
    fixed_by_with_layout(v, &ScalarsetLayout::Plain, a, b)
}

/// Whether atom `atom` occurs in `v` (treating `Value::Int` as an atom ONLY at
/// `ScalarsetLayout::IntKey` positions of `layout`).
fn mentions_with_layout(v: &Value, layout: &ScalarsetLayout, atom: SymAtom) -> bool {
    match v {
        Value::ModelValue(x) => atom == SymAtom::Model(*x),
        Value::Str(s) => atom == SymAtom::Str(*s),
        Value::Int(n) => layout.is_int_key() && i32::try_from(*n).is_ok_and(|k| atom == SymAtom::Int(k)),
        Value::Bool(_) | Value::Interval(..) => false,
        Value::Set(es) => {
            let elem = layout.set_elem();
            es.iter().any(|e| mentions_with_layout(e, elem, atom))
        }
        Value::Tuple(es) => {
            if let Some(rng_l) = layout.tuple_int_key_range() {
                (1..=es.len()).any(|i| i32::try_from(i).ok().is_some_and(|k| atom == SymAtom::Int(k)))
                    || es.iter().any(|e| mentions_with_layout(e, rng_l, atom))
            } else {
                es.iter().enumerate().any(|(i, e)| mentions_with_layout(e, layout.tuple_elem(i, es.len()), atom))
            }
        }
        Value::Record(fs) => fs.iter().any(|(k, x)| SymAtom::Str(*k) == atom || mentions_with_layout(x, layout.record_field(*k, fs), atom)),
        Value::Fcn(ps, _) => {
            let (dl, rl) = layout.fcn_parts();
            ps.iter().any(|(k, x)| mentions_with_layout(k, dl, atom) || mentions_with_layout(x, rl, atom))
        }
        Value::LazySet(_) | Value::LazyFcn(_) => true,
    }
}

/// Whether any moved `Str` atom matches a record or record-set field name inside `v`.
fn has_moved_record_field(v: &Value, image: &dyn Fn(SymAtom) -> Option<Value>) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::ModelValue(_) | Value::Interval(..) => false,
        Value::Set(es) | Value::Tuple(es) => es.iter().any(|e| has_moved_record_field(e, image)),
        Value::Record(fs) => fs.iter().any(|(k, x)| image(SymAtom::Str(*k)).is_some() || has_moved_record_field(x, image)),
        Value::Fcn(ps, _) => ps.iter().any(|(k, x)| has_moved_record_field(k, image) || has_moved_record_field(x, image)),
        Value::LazySet(l) => match &**l {
            LazySet::Enum(es) | LazySet::Product(es) => es.iter().any(|e| has_moved_record_field(e, image)),
            LazySet::Subset(x) | LazySet::KSubset(_, x) | LazySet::Seq(x) | LazySet::Union(x) => has_moved_record_field(x, image),
            LazySet::FcnSet(x, y) | LazySet::Cup(x, y) | LazySet::Cap(x, y) | LazySet::Diff(x, y) => {
                has_moved_record_field(x, image) || has_moved_record_field(y, image)
            }
            LazySet::RecordSet(fs) => fs.iter().any(|(k, x)| image(SymAtom::Str(*k)).is_some() || has_moved_record_field(x, image)),
            LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any | LazySet::Custom(_) => false,
        },
        Value::LazyFcn(_) => false,
    }
}

/// The local variables bound by an operator value's parameters (for a
/// LAMBDA).
pub(super) fn lambda_parts(e: &Expr) -> Option<(&[LocalId], &Expr)> {
    match &*e.kind {
        ExprKind::Lambda { params, body } => Some((params, body)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn join_is_an_upper_bound_and_idempotent() {
        let a = Sh::set(Sh::scalar(1));
        let b = Sh::set(Sh::scalar(2));
        let j = a.join(&b);
        assert_eq!(j.elems().mask(), 3);
        assert!(a.le(&j) && b.le(&j));
        assert_eq!(j.join(&j), j);
        assert_eq!(Sh::default().join(&a), a);
    }

    #[test]
    fn records_are_field_sensitive() {
        let mut m = BTreeMap::new();
        m.insert(Arc::from("acc"), Sh::scalar(1));
        m.insert(Arc::from("bal"), Sh::plain());
        let r = Sh::rec(m);
        assert_eq!(r.field("bal").mask(), 0);
        assert_eq!(r.field("acc").mask(), 1);
        assert_eq!(r.range().mask(), 1);
        let msgs = Sh::set(r);
        assert_eq!(msgs.elems().field("bal").mask(), 0);
    }

    #[test]
    fn tuples_of_different_lengths_join_by_position() {
        let a = Sh::tup(vec![Sh::scalar(1)]);
        let b = Sh::tup(vec![Sh::plain(), Sh::scalar(2)]);
        let j = a.join(&b);
        assert_eq!(j.index(1).mask(), 1);
        assert_eq!(j.index(2).mask(), 2);
        assert_eq!(j.range().mask(), 3);
        assert_eq!(j.dom().mask(), 0);
    }

    #[test]
    fn limit_keeps_the_mask() {
        let deep = Sh::set(Sh::set(Sh::set(Sh::scalar(4))));
        let cut = deep.limit(1);
        assert_eq!(cut.mask(), 4);
        assert!(deep.le(&cut));
    }

    #[test]
    fn transpositions_fix_symmetric_values() {
        use tlx_value::Sym;
        let (a, b, c) = (Sym::new("autosym_a"), Sym::new("autosym_b"), Sym::new("autosym_c"));
        let (ma, mb) = (SymAtom::Model(a), SymAtom::Model(b));
        let (sa, sb) = (SymAtom::Str(a), SymAtom::Str(b));
        let set = Value::set_from(vec![Value::ModelValue(a), Value::ModelValue(b)]).unwrap();
        assert_eq!(fixed_by(&set, ma, mb), Some(true));
        assert_eq!(fixed_by(&Value::ModelValue(a), ma, mb), Some(false));
        assert_eq!(fixed_by(&Value::ModelValue(c), ma, mb), Some(true));
        let pairs = Value::set_from(vec![set.clone(), Value::set_from(vec![Value::ModelValue(a), Value::ModelValue(c)]).unwrap()]).unwrap();
        assert_eq!(fixed_by(&pairs, ma, mb), Some(false));

        // Same-named ModelValue and Str stay strictly isolated in `fixed_by`.
        let str_set = Value::set_from(vec![Value::Str(a), Value::Str(b)]).unwrap();
        assert_eq!(fixed_by(&str_set, sa, sb), Some(true));
        assert_eq!(fixed_by(&Value::Str(a), sa, sb), Some(false));
        assert_eq!(fixed_by(&Value::Str(a), ma, mb), Some(true));
        assert_eq!(fixed_by(&Value::ModelValue(a), sa, sb), Some(true));
        // Mixed set `{"autosym_a", "autosym_b", autosym_a}` fixes Str swap and pins ModelValue(a).
        let mixed = Value::set_enum(vec![Value::Str(a), Value::Str(b), Value::ModelValue(a)]).unwrap();
        assert_eq!(fixed_by(&mixed, sa, sb), Some(true));
        assert_eq!(fixed_by(&mixed, ma, mb), Some(false));
        // Record with colliding field name is never fixed by a Str transposition.
        let rec = Value::record(vec![(a, Value::Int(0)), (b, Value::Int(1))]);
        assert_eq!(fixed_by(&rec, sa, sb), Some(false));
        assert_eq!(fixed_by(&rec, ma, mb), Some(true));
    }

    #[test]
    fn may_be_scalar_and_scalar_mask_are_monotone_under_any_widening() {
        assert!(!Sh::default().may_be_scalar());
        assert!(!Sh::seq(Sh::scalar(2)).may_be_scalar());
        assert_eq!(Sh::seq(Sh::scalar(2)).scalar_mask(), 0);
        assert!(Sh::plain().may_be_scalar());
        assert!(Sh::scalar(2).may_be_scalar());
        assert_eq!(Sh::scalar(2).scalar_mask(), 2);
        let widened = Sh::any(2);
        assert!(widened.may_be_scalar());
        assert_eq!(widened.scalar_mask(), 2);
        assert!(Sh::plain().le(&Sh::any(0)));
        assert!(Sh::any(0).may_be_scalar());
    }
}
