//! Set filters over sets of sequences decided on prefixes.
//!
//! `{s \in [1..n -> R] : P}` evaluates `P` on `|R|^n` sequences (and a
//! bounded `Seq(R)`, `UNION {[1..k -> R] : k \in 1..n}`, on all of their
//! lengths): `SortedSeqs == {s \in Seq(V) : \A i, j \in 1..Len(s) : i < j
//! => s[i] =< s[j]}` with 5 values up to length 8 is half a million
//! evaluations. When `P` reads `s` only as `s[i]` (with `i` not depending on
//! the components), `Len(s)` and `DOMAIN s`, and uses the components only
//! in comparisons, integer arithmetic and Boolean operators (definitions
//! applied are expanded, and closed pure constant subexpressions are
//! delegated to `Interp::eval`), `P` can be evaluated on a prefix
//! of `s` in three-valued logic (a component beyond the prefix unknown):
//! it is often decided by the prefix (a prefix that is not sorted), and
//! then has that value on every sequence extending it, which are
//! consecutive in the enumeration order (lexicographic). The sequences are
//! enumerated as a tree of prefixes, each decided subtree skipped or
//! emitted whole.
//!
//! Errors: before the prefixes of one length are evaluated, `P` is
//! evaluated with every component unknown, following every branch that
//! some sequence may take (a known condition, which is the same for all
//! sequences, takes its branch only), and each operation on an unknown
//! value is tried on every value it may have. If that evaluation meets no
//! possible error (an index outside `1..n`, a comparison of values it is
//! not defined on, arithmetic overflow, a non-Boolean operand of a Boolean
//! operator), no sequence's evaluation errs, so the order in which TLC
//! evaluates `P`'s parts (short-circuiting left to right) cannot change its
//! value, and three-valued logic gives the same value. Anything else (an
//! unsupported construct, a possible error) leaves the filter to the
//! interpreter.

mod compile;
mod const_eval;
mod interval;

use std::rc::Rc;

use tlx_sema::builtins::Builtin as B;
use tlx_value::{order, Value};

use crate::interp::Interp;

use interval::{int_bounds_of, int_val, range_int_info};

/// At most this many node evaluations in one evaluation of the predicate
/// with every component unknown (`SeqPred::check`).
const MAX_STEPS: usize = 1 << 20;

/// At most this many values an unknown value may have while checking.
pub(super) const MAX_CASES: usize = 1 << 10;

/// At most this many combinations of the values of unknown operands tried
/// while checking one operation.
const MAX_COMBINATIONS: usize = 1 << 16;

/// A set filter's predicate compiled for evaluation on prefixes.
pub(crate) struct SeqPred {
    pub(super) root: Node,
    pub(super) slots: usize,
    pub(super) quants: usize,
}

pub(super) enum Node {
    Lit(Value),
    /// A bound variable of a quantifier in the predicate.
    Slot(usize),
    /// `Len(s)`.
    Len,
    /// `DOMAIN s`.
    Domain,
    /// `s[i]`.
    At(Box<Node>),
    /// `s[k]` for a constant 0-based index `k` (`1 <= k + 1`).
    AtConst(usize),
    /// A strict builtin (`apply`).
    Op(B, Vec<Node>),
    /// `{a, b, ...}` of known values.
    SetEnum(Vec<Node>),
    And(Vec<Node>),
    Or(Vec<Node>),
    Implies(Box<Node>, Box<Node>),
    If(Box<(Node, Node, Node)>),
    /// `\A` or `\E` (number `id`): its variables (slot, index in
    /// `sets`).
    Quant {
        id: usize,
        exists: bool,
        vars: Vec<(usize, usize)>,
        sets: Vec<Node>,
        body: Box<Node>,
    },
}

impl Node {
    /// Whether evaluating `self` can only succeed with a `Value::Bool` (so
    /// unwrapping a singleton `And`/`Or`/`Implies` cannot skip the Boolean
    /// type check during `SeqPred::check`).
    pub(super) fn is_bool_guaranteed(&self) -> bool {
        match self {
            Node::Lit(Value::Bool(_)) | Node::And(_) | Node::Or(_) | Node::Implies(..) | Node::Quant { .. } => true,
            Node::Op(op, _) => {
                matches!(op, B::Eq | B::Neq | B::Lt | B::Le | B::Gt | B::Ge | B::In | B::NotIn | B::Equiv | B::Not)
            }
            _ => false,
        }
    }
}

/// A value in three-valued evaluation.
#[derive(Clone)]
pub(super) enum V {
    /// Known.
    K(Value),
    /// Unknown integer guaranteed to lie in `[lo, hi]` (`lo <= hi`, within TLC's i32 range).
    IntRange(i64, i64),
    /// Not known (it depends on a component beyond the prefix); while
    /// checking, the values it may have.
    U(Option<Rc<Vec<Value>>>),
}

pub(super) struct Eval<'a> {
    pub(super) ip: &'a Interp,
    pub(super) n: usize,
    /// The known components.
    pub(super) prefix: Vec<Value>,
    pub(super) slots: Vec<Value>,
    /// The sets of each quantifier (reused buffers).
    pub(super) sets: Vec<Vec<Value>>,
    /// Checking (`SeqPred::check`): every component unknown (some element
    /// of this range), operations on unknown values tried on every value
    /// they may have.
    pub(super) check: Option<&'a [Value]>,
    /// `(min, max)` of `range` when every element of `range` is an integer.
    pub(super) int_bounds: Option<(i64, i64)>,
    /// Narrowed integer bounds `(lo, hi)` of `s[prefix.len() + 1]` while
    /// binary-splitting its range slice.
    pub(super) next_bounds: Option<(i64, i64)>,
    pub(super) steps: usize,
}

impl SeqPred {
    /// The elements of `[1..n -> range]` satisfying the predicate, in
    /// enumeration order: `Ok(None)` if the predicate may fail on one (see
    /// the module documentation), else whether the enumeration completed.
    /// `v(x, Some(true))` visits an element known to satisfy it; an
    /// element the evaluation on prefixes does not decide (not expected
    /// after the check) is left to `v(x, None)`.
    pub(crate) fn filter(
        &self,
        ip: &Interp,
        n: usize,
        range: &[Value],
        v: &mut dyn FnMut(Value, Option<bool>) -> tlx_value::Result<bool>,
    ) -> tlx_value::Result<Option<bool>> {
        let (int_bounds, sorted_ints) = range_int_info(range);
        if !self.check(ip, n, range, int_bounds) {
            return Ok(None);
        }
        let mut ev = Eval {
            ip,
            n,
            prefix: Vec::with_capacity(n),
            slots: vec![Value::Bool(false); self.slots],
            sets: vec![Vec::new(); self.quants],
            check: None,
            int_bounds,
            next_bounds: None,
            steps: 0,
        };
        let mut idx = Vec::with_capacity(n);
        if sorted_ints && n >= 1 && range.len() > 1 {
            self.walk_split(&mut ev, range, &mut idx, 0, range.len(), v).map(Some)
        } else {
            self.walk(&mut ev, range, &mut idx, v).map(Some)
        }
    }

    /// Whether no evaluation of the predicate on a sequence of
    /// `[1..n -> range]` errs (every component unknown, every branch some
    /// sequence may take).
    fn check(&self, ip: &Interp, n: usize, range: &[Value], int_bounds: Option<(i64, i64)>) -> bool {
        let mut ev = Eval {
            ip,
            n,
            prefix: Vec::new(),
            slots: vec![Value::Bool(false); self.slots],
            sets: vec![Vec::new(); self.quants],
            check: Some(range),
            int_bounds,
            next_bounds: None,
            steps: 0,
        };
        match ev.node(&self.root) {
            Some(V::K(Value::Bool(_))) => true,
            Some(V::U(Some(vs))) => vs.iter().all(|v| matches!(v, Value::Bool(_))),
            _ => false,
        }
    }

    /// The sequences extending the prefix `ev.prefix` (positions `idx` in
    /// `range`).
    fn walk(
        &self,
        ev: &mut Eval,
        range: &[Value],
        idx: &mut Vec<usize>,
        v: &mut dyn FnMut(Value, Option<bool>) -> tlx_value::Result<bool>,
    ) -> tlx_value::Result<bool> {
        match ev.node(&self.root) {
            Some(V::K(Value::Bool(false))) => Ok(true),
            Some(V::K(Value::Bool(true))) => extensions(ev.n, range, idx, &ev.prefix, &mut |x| v(x, Some(true))),
            Some(V::U(_)) if ev.prefix.len() < ev.n => {
                for (i, r) in range.iter().enumerate() {
                    ev.prefix.push(r.clone());
                    idx.push(i);
                    let done = self.walk(ev, range, idx, v);
                    ev.prefix.pop();
                    idx.pop();
                    if !done? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => extensions(ev.n, range, idx, &ev.prefix, &mut |x| v(x, None)),
        }
    }
}

/// Every sequence of length `n` extending `prefix` (positions `idx` in
/// `range`), in enumeration order.
pub(super) fn extensions(
    n: usize,
    range: &[Value],
    idx: &[usize],
    prefix: &[Value],
    f: &mut dyn FnMut(Value) -> tlx_value::Result<bool>,
) -> tlx_value::Result<bool> {
    let k = prefix.len();
    let mut pos: Vec<usize> = idx.to_vec();
    pos.resize(n, 0);
    let mut cur: Vec<Value> = prefix.to_vec();
    cur.extend((k..n).map(|_| range[0].clone()));
    loop {
        if !f(Value::tuple(cur.clone()))? {
            return Ok(false);
        }
        let mut i = n;
        loop {
            if i == k {
                return Ok(true);
            }
            i -= 1;
            pos[i] += 1;
            if pos[i] < range.len() {
                cur[i] = range[pos[i]].clone();
                break;
            }
            pos[i] = 0;
            cur[i] = range[0].clone();
        }
    }
}

impl Eval<'_> {
    /// An unknown value that may have the values `vs` (while checking).
    fn unknown(&self, vs: impl FnOnce() -> Vec<Value>) -> V {
        V::U(self.check.map(|_| Rc::new(vs())))
    }

    /// An unknown Boolean.
    pub(super) fn unknown_bool(&self) -> V {
        self.unknown(|| vec![Value::Bool(false), Value::Bool(true)])
    }

    #[inline]
    fn at_index(&self, idx0: usize) -> V {
        if let Some(v) = self.prefix.get(idx0) {
            V::K(v.clone())
        } else if idx0 == self.prefix.len() {
            if let Some((lo, hi)) = self.next_bounds.or(self.int_bounds) {
                int_val(lo, hi)
            } else {
                self.unknown(|| self.check.unwrap_or_default().to_vec())
            }
        } else if let Some((lo, hi)) = self.int_bounds {
            int_val(lo, hi)
        } else {
            self.unknown(|| self.check.unwrap_or_default().to_vec())
        }
    }

    /// `None`: fails (possibly, while checking).
    pub(super) fn node(&mut self, e: &Node) -> Option<V> {
        if self.check.is_some() {
            self.steps += 1;
            if self.steps > MAX_STEPS {
                return None;
            }
        }
        Some(match e {
            Node::Lit(v) => V::K(v.clone()),
            Node::Slot(i) => V::K(self.slots[*i].clone()),
            Node::Len => V::K(Value::Int(self.n as i64)),
            Node::Domain => V::K(Value::Interval(1, self.n as i64)),
            Node::At(i) => match self.node(i)? {
                V::K(Value::Int(i)) if i >= 1 && i as usize <= self.n => self.at_index(i as usize - 1),
                _ => return None,
            },
            Node::AtConst(idx0) => {
                if *idx0 < self.n {
                    self.at_index(*idx0)
                } else {
                    return None;
                }
            }
            Node::And(es) => self.junction(es, false)?,
            Node::Or(es) => self.junction(es, true)?,
            Node::Implies(a, b) => match self.boolean(a)? {
                Some(false) => V::K(Value::Bool(true)),
                Some(true) => match self.boolean(b)? {
                    Some(b) => V::K(Value::Bool(b)),
                    None => self.unknown_bool(),
                },
                None => match self.boolean(b)? {
                    Some(true) => V::K(Value::Bool(true)),
                    _ => self.unknown_bool(),
                },
            },
            Node::If(ite) => match self.boolean(&ite.0)? {
                Some(true) => self.node(&ite.1)?,
                Some(false) => self.node(&ite.2)?,
                None => {
                    let (a, b) = (self.node(&ite.1)?, self.node(&ite.2)?);
                    match (a, b) {
                        (V::K(x), V::K(y)) if order::certainly_equal(&x, &y) => V::K(x),
                        (a, b) if int_bounds_of(&a).is_some() && int_bounds_of(&b).is_some() => {
                            let (a0, a1) = int_bounds_of(&a).unwrap();
                            let (b0, b1) = int_bounds_of(&b).unwrap();
                            int_val(a0.min(b0), a1.max(b1))
                        }
                        (_, _) if self.check.is_none() => V::U(None),
                        (a, b) => {
                            let mut vs = cases(&a)?;
                            for y in cases(&b)? {
                                if !vs.iter().any(|v| order::certainly_equal(v, &y)) {
                                    vs.push(y);
                                }
                            }
                            if vs.len() > MAX_CASES {
                                return None;
                            }
                            self.unknown(|| vs)
                        }
                    }
                }
            },
            Node::Quant { id, exists, vars, sets, body } => {
                // (A quantifier is not evaluated inside itself: its buffer
                // is free.)
                let mut elems = std::mem::take(&mut self.sets[*id]);
                elems.clear();
                let mut any_empty = false;
                for s in sets {
                    match self.node(s) {
                        Some(V::K(s @ (Value::Set(_) | Value::Interval(..)))) => {
                            let Ok(len) = tlx_value::ops::size(&s) else {
                                self.sets[*id] = elems;
                                return None;
                            };
                            any_empty |= len == 0;
                            elems.push(s);
                        }
                        _ => {
                            self.sets[*id] = elems;
                            return None;
                        }
                    }
                }
                if any_empty {
                    self.sets[*id] = elems;
                    return Some(V::K(Value::Bool(!*exists)));
                }
                let mut unknown = false;
                let decided = self.quant(*exists, vars, &elems, body, vars.len(), &mut unknown);
                self.sets[*id] = elems;
                if decided? {
                    V::K(Value::Bool(*exists))
                } else if unknown {
                    self.unknown_bool()
                } else {
                    V::K(Value::Bool(!*exists))
                }
            }
            Node::SetEnum(es) => {
                let mut vs = Vec::with_capacity(es.len());
                for e in es {
                    match self.node(e)? {
                        V::K(v) => vs.push(v),
                        V::IntRange(..) | V::U(_) => return None,
                    }
                }
                V::K(Value::set_from(vs).ok()?)
            }
            Node::Op(op, args) => match args.as_slice() {
                [a] => {
                    let a = self.node(a)?;
                    self.op(*op, &[a])?
                }
                [a, b] => {
                    let a = self.node(a)?;
                    let b = self.node(b)?;
                    self.op(*op, &[a, b])?
                }
                _ => return None,
            },
        })
    }

    /// The instances of a quantifier for the first `k` bound variables
    /// (`vars[..k]`): whether one decided it (`exists`: one is TRUE, else one
    /// is FALSE); `unknown`: one is not known. Recurses from `k = vars.len()`
    /// down to `0` so `vars[0]` varies fastest (innermost loop), matching
    /// TLC's `ContextEnumerator` and `Interp::for_each_binding`.
    fn quant(&mut self, exists: bool, vars: &[(usize, usize)], sets: &[Value], body: &Node, k: usize, unknown: &mut bool) -> Option<bool> {
        if k == 0 {
            return Some(match self.boolean(body)? {
                Some(b) => b == exists,
                None => {
                    *unknown = true;
                    false
                }
            });
        }
        let (slot, set) = vars[k - 1];
        // (The enumeration order of a set or an interval is its order.)
        match &sets[set] {
            Value::Interval(lo, hi) => {
                for i in *lo..=*hi {
                    self.slots[slot] = Value::Int(i);
                    if self.quant(exists, vars, sets, body, k - 1, unknown)? {
                        return Some(true);
                    }
                }
            }
            Value::Set(es) => {
                for v in es.iter() {
                    self.slots[slot] = v.clone();
                    if self.quant(exists, vars, sets, body, k - 1, unknown)? {
                        return Some(true);
                    }
                }
            }
            _ => return None,
        }
        Some(false)
    }

    /// `/\` (`or` false) or `\/` of `es`.
    fn junction(&mut self, es: &[Node], or: bool) -> Option<V> {
        let mut unknown = false;
        for e in es {
            match self.boolean(e)? {
                Some(b) if b == or => return Some(V::K(Value::Bool(or))),
                Some(_) => {}
                None => unknown = true,
            }
        }
        Some(if unknown { self.unknown_bool() } else { V::K(Value::Bool(!or)) })
    }

    /// A Boolean operand: its value if known.
    fn boolean(&mut self, e: &Node) -> Option<Option<bool>> {
        match self.node(e)? {
            V::K(Value::Bool(b)) => Some(Some(b)),
            V::U(Some(vs)) => match vs.as_slice() {
                [Value::Bool(b)] => Some(Some(*b)),
                vs if vs.iter().all(|v| matches!(v, Value::Bool(_))) => Some(None),
                _ => None,
            },
            V::U(None) => Some(None),
            _ => None,
        }
    }

    fn op(&mut self, op: B, vs: &[V]) -> Option<V> {
        match vs {
            [V::K(x)] => return Some(V::K(apply(self.ip, op, &[x])?)),
            [V::K(x), V::K(y)] => return Some(V::K(apply(self.ip, op, &[x, y])?)),
            _ => {}
        }
        if let Some(r) = self.op_int_range(op, vs) {
            return r;
        }
        if self.check.is_none() {
            return Some(V::U(None));
        }
        // An unknown operand: the operation must be defined whatever its
        // value is; the result may be any of the results.
        let cs = vs.iter().map(cases).collect::<Option<Vec<_>>>()?;
        if cs.iter().map(Vec::len).product::<usize>() > MAX_COMBINATIONS {
            return None;
        }
        let mut out: Vec<Value> = Vec::new();
        let mut args: Vec<&Value> = Vec::with_capacity(cs.len());
        let ip = self.ip;
        if !combinations(&cs, &mut args, &mut |a| {
            let Some(r) = apply(ip, op, a) else { return false };
            if !out.iter().any(|v| order::certainly_equal(v, &r)) {
                out.push(r);
            }
            out.len() <= MAX_CASES
        }) {
            return None;
        }
        Some(V::U(Some(Rc::new(out))))
    }
}

/// The values a value may have (while checking).
fn cases(v: &V) -> Option<Vec<Value>> {
    match v {
        V::K(v) => Some(vec![v.clone()]),
        V::IntRange(lo, hi) => {
            let len = (*hi as i128 - *lo as i128 + 1).max(0);
            if len > MAX_CASES as i128 {
                return None;
            }
            Some((*lo..=*hi).map(Value::Int).collect())
        }
        V::U(vs) => vs.as_ref().map(|vs| vs.to_vec()),
    }
}

/// Calls `f` on every combination of one value of each of `cs` (after
/// `args`) while it returns true; false if it returned false.
fn combinations<'v>(cs: &'v [Vec<Value>], args: &mut Vec<&'v Value>, f: &mut dyn FnMut(&[&Value]) -> bool) -> bool {
    let Some((first, rest)) = cs.split_first() else { return f(args) };
    for v in first {
        args.push(v);
        let ok = combinations(rest, args, f);
        args.pop();
        if !ok {
            return false;
        }
    }
    true
}

/// A strict builtin on known values, delegating to `Interp::builtin2` and
/// `builtins::builtin1` (`None` where evaluation fails).
pub(super) fn apply(ip: &Interp, op: B, a: &[&Value]) -> Option<Value> {
    match (op, a) {
        (B::Not, [Value::Bool(b)]) => Some(Value::Bool(!*b)),
        (B::Equiv, [Value::Bool(x), Value::Bool(y)]) => Some(Value::Bool(*x == *y)),
        (B::Neg, [x]) => crate::builtins::builtin1(op, x).ok(),
        (B::Eq | B::Neq | B::In | B::NotIn | B::Lt | B::Le | B::Gt | B::Ge | B::Plus | B::Minus | B::Mul | B::DotDot, [x, y]) => {
            ip.builtin2(op, x, y).ok()
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_sema::hir::{DefKind, ExprKind as H};
    use tlx_value::{ops, Value};

    use crate::env::Env;
    use crate::eval::Ctx;
    use crate::interp::Interp;

    use super::SeqPred;

    fn load_interp(body: &str, paranoid: bool) -> Arc<Interp> {
        let dir = tlx_testkit::TempDir::new("seqfilter-mod");
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));
        let prog = tlx_sema::Program::load(&path, &[]).expect("load program");
        let mut ip = Interp::new(prog, Default::default()).expect("new interp");
        Arc::get_mut(&mut ip).expect("unique Interp").set_paranoid(paranoid);
        ip
    }

    fn compile_pred(ip: &Arc<Interp>, name: &str) -> SeqPred {
        let def = ip.root_def(name).unwrap_or_else(|| panic!("missing def {name}"));
        let DefKind::Op(expr) = &ip.prog.defs[def.idx()].kind else { panic!("{name} is not an Op") };
        let H::SetFilter { bound, pred } = &*expr.kind else { panic!("{name} is not a SetFilter") };
        SeqPred::compile(ip, &bound.vars, pred, &Env::default()).unwrap_or_else(|| panic!("{name} must compile as SeqPred"))
    }

    fn eval_filter_elems(ip: &Arc<Interp>, name: &str) -> Result<Vec<Value>, String> {
        let def = ip.root_def(name).unwrap_or_else(|| panic!("missing def {name}"));
        let DefKind::Op(expr) = &ip.prog.defs[def.idx()].kind else { panic!("{name} is not an Op") };
        let set = ip.eval(expr, &Env::default(), &Ctx::NONE).map_err(|e| e.to_string())?;
        ops::enumerate_normalized(&set).map_err(|e| e.to_string())
    }

    #[test]
    fn quant_matches_context_enumerator_order_across_arities_and_nesting() {
        let spec = r#"
EXTENDS Integers, Sequences
Exists2 == {s \in [1..2 -> {1, 2}] :
    \E i, j \in 1..Len(s) :
        IF i = 1 /\ j = 2 THEN TRUE
        ELSE IF i = 2 /\ j = 1 THEN s[1] = "boom"
        ELSE FALSE}
Forall2 == {s \in [1..2 -> {1, 2}] :
    \A i, j \in 1..Len(s) :
        IF i = 1 /\ j = 2 THEN FALSE
        ELSE IF i = 2 /\ j = 1 THEN s[1] = "boom"
        ELSE TRUE}
ZeroBased == {s \in [1..2 -> {1, 2}] :
    \E i, j \in 0..(Len(s) - 1) :
        IF i = 0 /\ j = 1 THEN TRUE
        ELSE IF i = 1 /\ j = 0 THEN s[1] = "boom"
        ELSE FALSE}
Exists3FastI == {s \in [1..2 -> {1, 2}] :
    \E i \in 1..Len(s), j \in {1, 2}, k \in 0..1 :
        IF i = 1 /\ j = 1 /\ k = 1 THEN TRUE
        ELSE IF i = 2 /\ j = 1 /\ k = 0 THEN s[1] = "boom"
        ELSE FALSE}
Exists3FastJ == {s \in [1..2 -> {1, 2}] :
    \E i \in 1..Len(s), j \in {1, 2}, k \in 0..1 :
        IF i = 1 /\ j = 1 /\ k = 1 THEN TRUE
        ELSE IF i = 1 /\ j = 2 /\ k = 0 THEN s[1] = "boom"
        ELSE FALSE}
Forall3 == {s \in [1..2 -> {1, 2}] :
    \A i \in 1..Len(s), j \in {1, 2}, k \in 0..1 :
        IF i = 1 /\ j = 1 /\ k = 1 THEN FALSE
        ELSE IF i = 2 /\ j = 1 /\ k = 0 THEN s[1] = "boom"
        ELSE TRUE}
NestedExists == {s \in [1..2 -> {1, 2}] :
    \E i \in 1..Len(s) : (\E j \in 1..Len(s) :
        IF i = 1 /\ j = 2 THEN TRUE
        ELSE IF i = 2 /\ j = 1 THEN s[1] = "boom"
        ELSE FALSE)}
NestedForall == {s \in [1..2 -> {1, 2}] :
    \A i \in 1..Len(s) : (\A j \in 1..Len(s) :
        IF i = 1 /\ j = 2 THEN FALSE
        ELSE IF i = 2 /\ j = 1 THEN s[1] = "boom"
        ELSE TRUE)}
EmptyFirstExists == {s \in [1..2 -> {1, 2}] :
    \E i \in {}, j \in 1..Len(s) : s[1] = "boom"}
EmptyIntervalForall == {s \in [1..2 -> {1, 2}] :
    \A i \in 2..1, j \in 1..Len(s) : s[1] = "boom"}
ValidMultiBound == {s \in [1..2 -> {1, 2}] :
    \E i \in 1..Len(s), j \in {1, 2}, k \in 0..1 : i = 2 /\ j = 1 /\ k = 0 /\ s[i] = j}
"#;
        let fast = load_interp(spec, false);
        let ref_ip = load_interp(spec, true);
        let range = [Value::Int(1), Value::Int(2)];

        for name in ["Exists2", "Forall2", "ZeroBased", "Exists3FastI", "Exists3FastJ", "Forall3"] {
            let pred = compile_pred(&fast, name);
            assert!(pred.quants >= 1, "{name} must exercise runtime Node::Quant");
            assert_eq!(
                pred.filter(&fast, 2, &range, &mut |_, _| Ok(true)).expect("filter"),
                None,
                "{name}: SeqPred::check must detect the earlier ContextEnumerator error and decline"
            );
            let err_fast = eval_filter_elems(&fast, name).expect_err(&format!("{name} fast must err"));
            let err_ref = eval_filter_elems(&ref_ip, name).expect_err(&format!("{name} ref must err"));
            assert!(err_fast.contains("boom") || err_fast.contains("compare"), "{name} fast: {err_fast}");
            assert_eq!(err_fast, err_ref, "{name} fast and paranoid ref errors must match");
        }

        for (name, expected_len) in [
            ("NestedExists", 4usize),
            ("NestedForall", 0usize),
            ("EmptyFirstExists", 0usize),
            ("EmptyIntervalForall", 4usize),
            ("ValidMultiBound", 2usize),
        ] {
            let pred = compile_pred(&fast, name);
            assert!(pred.quants >= 1, "{name} must exercise runtime Node::Quant");
            let mut visited = Vec::new();
            let handled = pred
                .filter(&fast, 2, &range, &mut |x, known| {
                    assert_eq!(known, Some(true), "{name}: decided prefix must emit known=Some(true)");
                    visited.push(x);
                    Ok(true)
                })
                .expect("filter");
            assert_eq!(handled, Some(true), "{name} must be handled directly by SeqPred");
            let fast_elems = eval_filter_elems(&fast, name).unwrap_or_else(|e| panic!("{name} fast: {e}"));
            let ref_elems = eval_filter_elems(&ref_ip, name).unwrap_or_else(|e| panic!("{name} ref: {e}"));
            assert_eq!(fast_elems.len(), expected_len, "{name} len");
            assert_eq!(visited, ref_elems, "{name} SeqPred vs ref");
            assert_eq!(fast_elems, ref_elems, "{name} fast vs ref");
        }
    }

    #[test]
    fn quant_validates_32bit_interval_bounds_before_short_circuit_or_empty() {
        let spec = r#"
EXTENDS Integers, Sequences
OverflowLiteral == {s \in [1..2 -> {1, 2}] :
    \E i \in (-1500000000..1500000000) : i = -1500000000 \/ s[1] = 1}
OverflowDynamic == {s \in [1..2 -> {1, 2}] :
    \E i \in (-1500000000..(1500000000 + Len(s))) : i = -1500000000 \/ s[1] = 1}
EmptyThenOverflow == {s \in [1..2 -> {1, 2}] :
    \E i \in {}, j \in (-1500000000..1500000000) : s[1] = 1}
OverflowThenEmpty == {s \in [1..2 -> {1, 2}] :
    \E i \in (-1500000000..1500000000), j \in {} : s[1] = 1}
"#;
        let fast = load_interp(spec, false);
        let ref_ip = load_interp(spec, true);
        let range = [Value::Int(1), Value::Int(2)];

        for name in ["OverflowLiteral", "OverflowDynamic", "EmptyThenOverflow", "OverflowThenEmpty"] {
            let pred = compile_pred(&fast, name);
            assert!(pred.quants >= 1, "{name} must exercise runtime Node::Quant");
            assert_eq!(
                pred.filter(&fast, 2, &range, &mut |_, _| Ok(true)).expect("filter"),
                None,
                "{name}: SeqPred must reject overflowing interval bounds and fall back"
            );
            let err_fast = eval_filter_elems(&fast, name).expect_err(&format!("{name} fast must err"));
            let err_ref = eval_filter_elems(&ref_ip, name).expect_err(&format!("{name} ref must err"));
            assert!(err_fast.contains("Size of interval value exceeds the maximum representable size (32bits)"), "{name} fast: {err_fast}");
            assert_eq!(err_fast, err_ref, "{name} fast and paranoid ref errors must match");
        }
    }
}
