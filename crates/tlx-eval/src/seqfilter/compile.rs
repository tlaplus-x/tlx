//! HIR-to-`Node` compilation and quantifier unrolling for `seqfilter`.
//!
//! Closed pure constant subexpressions are delegated to `Interp::eval` through
//! `super::const_eval` under explicit purity and work-budget guards.

use std::cell::OnceCell;
use std::rc::Rc;
use std::sync::Arc;

use tlx_front::ast::QuantKind;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{Bound, BoundVars, DefId, DefKind, Expr, ExprKind as H, LocalId, OpRef};
use tlx_value::Value;

use crate::env::{Binding, Env};
use crate::interp::{ConstVal, Interp};

use super::const_eval::MAX_CONST_TOTAL_WORK;
use super::{apply, Node, SeqPred};

/// At most this many nested expansions of definitions (or constant-arg/LET
/// evaluations) in the predicate.
pub(super) const MAX_INLINE: usize = 32;

/// At most this many nodes in the compiled predicate.
const MAX_NODES: usize = 4096;

/// At most this many iterations of a constant-domain quantifier unrolled at
/// compile time into a flat junction.
const MAX_UNROLL: usize = 64;

/// Cached outcome of evaluating a by-name argument as a compile-time constant.
#[derive(Clone)]
pub(super) enum ArgConst {
    Val(Value),
    NotConst,
}

/// Outcome of trying to evaluate a subexpression as a pure compile-time constant.
pub(super) enum ConstEval {
    Value(Value),
    NotConst,
    Error,
}

/// What a name stands for while compiling.
#[derive(Clone)]
pub(super) enum Name {
    /// The filtered sequence.
    Seq,
    /// A known compile-time constant value (e.g. an unrolled quantifier var).
    Lit(Value),
    Slot(usize),
    /// A parameter of an expanded definition: its argument, passed by name
    /// (compiled in `scope`). Constant results are cached in `lit` so repeated
    /// references during bounded recursive unfolding stay linear.
    Arg {
        expr: Expr,
        scope: Scope,
        lit: Rc<OnceCell<ArgConst>>,
    },
}

/// A `LET` definition in lexical scope during predicate compilation.
#[derive(Clone)]
pub(super) struct LetEntry {
    pub(super) scope: Scope,
    pub(super) lit: Rc<OnceCell<ArgConst>>,
}

/// Persistent lexical scope during predicate compilation so by-name arguments
/// and nested `LET` / recursive expansions resolve in their defining scope.
#[derive(Clone, Default)]
pub(super) struct Scope {
    names: Rc<[(LocalId, Name)]>,
    lets: Rc<[(DefId, LetEntry)]>,
}

impl Scope {
    pub(super) fn lookup_local(&self, l: LocalId) -> Option<&Name> {
        self.names.iter().rev().find(|(x, _)| *x == l).map(|(_, n)| n)
    }

    pub(super) fn lookup_let(&self, d: DefId) -> Option<&LetEntry> {
        self.lets.iter().rev().find(|(x, _)| *x == d).map(|(_, e)| e)
    }

    fn extend_names(&self, extra: impl IntoIterator<Item = (LocalId, Name)>) -> Scope {
        let mut names = self.names.to_vec();
        names.extend(extra);
        Scope { names: Rc::from(names), lets: self.lets.clone() }
    }

    fn with_let(&self, d: DefId, entry: LetEntry) -> Scope {
        let mut lets = self.lets.to_vec();
        lets.push((d, entry));
        Scope { names: self.names.clone(), lets: Rc::from(lets) }
    }
}

pub(super) struct Compiler<'a> {
    pub(super) ip: &'a Arc<Interp>,
    pub(super) env: &'a Env,
    pub(super) string_makers: crate::strings::StringMakers<'a>,
    slots: usize,
    quants: usize,
    nodes: usize,
    pub(super) depth: usize,
    pub(super) const_evals: usize,
    pub(super) const_work_remaining: usize,
}

impl SeqPred {
    /// The predicate `pred` (in `env`) of a filter with bound variables
    /// `vars`, if it has the form described in the module documentation.
    pub(crate) fn compile(ip: &Arc<Interp>, vars: &BoundVars, pred: &Expr, env: &Env) -> Option<SeqPred> {
        Self::compile_with_budget(ip, vars, pred, env, MAX_CONST_TOTAL_WORK)
    }

    pub(super) fn compile_with_budget(
        ip: &Arc<Interp>,
        vars: &BoundVars,
        pred: &Expr,
        env: &Env,
        const_work_budget: usize,
    ) -> Option<SeqPred> {
        let BoundVars::Many(ls) = vars else { return None };
        let [x] = ls.as_slice() else { return None };
        let scope = Scope::default().extend_names([(*x, Name::Seq)]);
        let mut c = Compiler {
            ip,
            env,
            string_makers: crate::strings::StringMakers::typed(ip),
            slots: 0,
            quants: 0,
            nodes: 0,
            depth: 0,
            const_evals: 0,
            const_work_remaining: const_work_budget,
        };
        let root = c.expr(pred, &scope)?;
        Some(SeqPred { root, slots: c.slots, quants: c.quants })
    }
}

impl Compiler<'_> {
    fn node(&mut self, n: Node) -> Option<Node> {
        if let Node::Lit(v) = &n {
            if !matches!(v, Value::Bool(_) | Value::Int(_) | Value::ModelValue(_) | Value::Interval(..)) && !self.charge_lit_work(&[v]) {
                return None;
            }
        }
        self.nodes += 1;
        (self.nodes <= MAX_NODES).then_some(n)
    }

    /// Whether `e` denotes the filtered sequence (in `scope`).
    fn is_seq(&self, e: &Expr, scope: &Scope) -> bool {
        match &*e.kind {
            H::Local(l) => match scope.lookup_local(*l) {
                Some(Name::Seq) => true,
                Some(Name::Arg { expr, scope: arg_scope, .. }) => self.is_seq(expr, arg_scope),
                _ => false,
            },
            _ => false,
        }
    }

    fn exprs(&mut self, es: &[Expr], scope: &Scope) -> Option<Vec<Node>> {
        es.iter().map(|e| self.expr(e, scope)).collect()
    }

    fn apply_def(&mut self, d: DefId, args: &[Expr], scope: &Scope) -> Option<Node> {
        let d = self.ip.redirect_def(d);
        if let Some(v) = self.ip.def_value.get(&d) {
            return args.is_empty().then(|| self.node(Node::Lit(v.clone())))?;
        }
        if args.is_empty() && self.ip.is_const_def(d) {
            if let Some(cached) = self.ip.const_cache[d.idx()].get() {
                return match cached {
                    Ok(v) => self.node(Node::Lit(v.clone())),
                    Err(_) => None,
                };
            }
        }
        let def = &self.ip.prog.defs[d.idx()];
        if let Some(b) = def.builtin {
            return self.builtin(b, args, scope);
        }
        if self.ip.def_effectful_strict[d.idx()] || !self.ip.def_defer_errors[d.idx()] {
            return None;
        }
        let DefKind::Op(body) = &def.kind else { return None };
        if self.depth >= MAX_INLINE || def.params.len() != args.len() {
            return None;
        }
        let (base_scope, let_lit) = if self.ip.prog.def_is_let(d) {
            let entry = scope.lookup_let(d)?;
            if args.is_empty() {
                if let Some(ArgConst::Val(v)) = entry.lit.get() {
                    return self.node(Node::Lit(v.clone()));
                }
            }
            let base = if args.is_empty() {
                entry.scope.clone()
            } else {
                // Re-bind recursive parameterized LETs in their own callee scope
                // without creating an `Rc` cycle in `LetEntry`.
                entry.scope.with_let(d, LetEntry { scope: entry.scope.clone(), lit: Rc::new(OnceCell::new()) })
            };
            (base, args.is_empty().then(|| entry.lit.clone()))
        } else {
            (Scope::default(), None)
        };
        let bindings: Vec<(LocalId, Name)> = def
            .params
            .iter()
            .zip(args)
            .map(|(p, a)| {
                let name = if self.is_seq(a, scope) {
                    Name::Seq
                } else {
                    Name::Arg { expr: a.clone(), scope: scope.clone(), lit: Rc::new(OnceCell::new()) }
                };
                (*p, name)
            })
            .collect();
        let callee_scope = if bindings.is_empty() { base_scope } else { base_scope.extend_names(bindings) };
        self.depth += 1;
        let r = self.expr(body, &callee_scope);
        self.depth -= 1;
        if let (Some(lit), Some(Node::Lit(v))) = (let_lit, &r) {
            let _ = lit.set(ArgConst::Val(v.clone()));
        }
        r
    }

    fn expr(&mut self, e: &Expr, scope: &Scope) -> Option<Node> {
        // Fast path for atomic leaves before scanning for constant subtrees.
        match &*e.kind {
            H::Num(n) => return (*n <= i32::MAX as i128).then(|| self.node(Node::Lit(Value::Int(*n as i64))))?,
            H::Bool(b) => return self.node(Node::Lit(Value::Bool(*b))),
            H::Str(s) => return self.node(Node::Lit(Value::Str(self.ip.syms.get(s)))),
            H::Const(c) => {
                return match &self.ip.consts[c.idx()] {
                    Some(ConstVal::Value(v)) => self.node(Node::Lit(v.clone())),
                    Some(ConstVal::Def(d)) => self.apply_def(*d, &[], scope),
                    _ => None,
                };
            }
            H::Local(l) => {
                return match scope.lookup_local(*l) {
                    Some(Name::Lit(v)) => self.node(Node::Lit(v.clone())),
                    Some(Name::Slot(i)) => self.node(Node::Slot(*i)),
                    Some(Name::Arg { expr, scope: arg_scope, lit }) => {
                        if let Some(ArgConst::Val(v)) = lit.get() {
                            return self.node(Node::Lit(v.clone()));
                        }
                        let expr = expr.clone();
                        let arg_scope = arg_scope.clone();
                        let lit = lit.clone();
                        let r = self.expr(&expr, &arg_scope)?;
                        if let Node::Lit(v) = &r {
                            let _ = lit.set(ArgConst::Val(v.clone()));
                        }
                        Some(r)
                    }
                    Some(Name::Seq) => None,
                    None => match self.env.lookup(*l) {
                        Some(Binding::Val(v)) => self.node(Node::Lit(v.clone())),
                        _ => None,
                    },
                };
            }
            H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                if let Some(entry) = scope.lookup_let(*d) {
                    if let Some(ArgConst::Val(v)) = entry.lit.get() {
                        return self.node(Node::Lit(v.clone()));
                    }
                }
            }
            _ => {}
        }

        // Delegate any closed pure constant subexpression whose work is
        // provably bounded directly to `Interp::eval`.
        match self.try_eval_const(e, scope) {
            ConstEval::Value(v) => return self.node(Node::Lit(v)),
            ConstEval::Error => return None,
            ConstEval::NotConst => {}
        }

        let n = match &*e.kind {
            H::SetEnum(es) => {
                let ns = self.exprs(es, scope)?;
                if ns.iter().all(|n| matches!(n, Node::Lit(_))) {
                    let refs: Vec<&Value> = ns
                        .iter()
                        .map(|n| match n {
                            Node::Lit(v) => v,
                            _ => unreachable!(),
                        })
                        .collect();
                    if !self.charge_lit_work(&refs) {
                        return None;
                    }
                    let vs: Vec<Value> = ns
                        .into_iter()
                        .map(|n| match n {
                            Node::Lit(v) => v,
                            _ => unreachable!(),
                        })
                        .collect();
                    Node::Lit(Value::set_literal(vs).ok()?)
                } else {
                    Node::SetEnum(ns)
                }
            }
            H::FnApp { func, args } if self.is_seq(func, scope) => match args.as_slice() {
                [i] => match self.expr(i, scope)? {
                    Node::Lit(Value::Int(k)) if k >= 1 => Node::AtConst((k - 1) as usize),
                    idx => Node::At(Box::new(idx)),
                },
                _ => return None,
            },
            H::Builtin { op, args } | H::Apply { op: OpRef::Builtin(op), args } => return self.builtin(*op, args, scope),
            H::Apply { op: OpRef::Def(d), args } => return self.apply_def(*d, args, scope),
            H::Let { defs, body } => {
                let mut let_scope = scope.clone();
                for d in defs {
                    if matches!(self.ip.prog.defs[d.idx()].kind, DefKind::Op(_) | DefKind::Fn { .. }) {
                        let entry = LetEntry { scope: let_scope.clone(), lit: Rc::new(OnceCell::new()) };
                        let_scope = let_scope.with_let(*d, entry);
                    }
                }
                return self.expr(body, &let_scope);
            }
            H::And(es) => return self.compile_junction(es, false, scope),
            H::Or(es) => return self.compile_junction(es, true, scope),
            H::If { cond, then, els } => match self.expr(cond, scope)? {
                Node::Lit(Value::Bool(true)) => return self.expr(then, scope),
                Node::Lit(Value::Bool(false)) => return self.expr(els, scope),
                Node::Lit(_) => return None,
                cond => Node::If(Box::new((cond, self.expr(then, scope)?, self.expr(els, scope)?))),
            },
            H::Quant { kind, bounds, body } => {
                let exists = *kind == QuantKind::Exists;
                let sets = bounds.iter().map(|b| self.expr(&b.set, scope)).collect::<Option<Vec<_>>>()?;
                if let Some(unrolled) = self.try_unroll_quant(exists, bounds, &sets, body, scope) {
                    return Some(unrolled);
                }
                let mut vars = Vec::new();
                let mut extra = Vec::new();
                for (k, b) in bounds.iter().enumerate() {
                    let BoundVars::Many(ls) = &b.vars else { return None };
                    for l in ls {
                        vars.push((self.slots, k));
                        extra.push((*l, Name::Slot(self.slots)));
                        self.slots += 1;
                    }
                }
                let inner_scope = scope.extend_names(extra);
                let body = self.expr(body, &inner_scope)?;
                self.quants += 1;
                Node::Quant { id: self.quants - 1, exists, vars, sets, body: Box::new(body) }
            }
            _ => return None,
        };
        self.node(n)
    }

    /// Compile `/\` (`or = false`) or `\/` (`or = true`), folding constant
    /// operands while preserving earlier non-constant operands before an
    /// absorbing constant so `SeqPred::check` still checks them for errors.
    fn compile_junction(&mut self, es: &[Expr], or: bool, scope: &Scope) -> Option<Node> {
        let mut kept = Vec::with_capacity(es.len());
        for e in es {
            match self.expr(e, scope)? {
                Node::Lit(Value::Bool(b)) if b == or => {
                    if kept.is_empty() {
                        return self.node(Node::Lit(Value::Bool(or)));
                    }
                    kept.push(Node::Lit(Value::Bool(or)));
                    break;
                }
                Node::Lit(Value::Bool(_)) => {}
                Node::Lit(_) => return None,
                Node::And(inner) if !or => kept.extend(inner),
                Node::Or(inner) if or => kept.extend(inner),
                n => kept.push(n),
            }
        }
        match kept.len() {
            0 => self.node(Node::Lit(Value::Bool(!or))),
            1 if kept[0].is_bool_guaranteed() => Some(kept.pop().unwrap()),
            _ => self.node(if or { Node::Or(kept) } else { Node::And(kept) }),
        }
    }

    /// Unroll a small constant-domain quantifier (`<= MAX_UNROLL` total
    /// instances) into a flat junction so inner dependent bounds (like
    /// `\A i \in 1..P : \A j \in (i+1)..P : s[i] =< s[j]`) fold into direct
    /// `AtConst` comparisons with zero runtime quantifier overhead.
    fn try_unroll_quant(&mut self, exists: bool, bounds: &[Bound], sets: &[Node], body: &Expr, scope: &Scope) -> Option<Node> {
        let mut slots: Vec<(LocalId, Vec<Value>)> = Vec::new();
        let mut total: usize = 1;
        for (b, s) in bounds.iter().zip(sets) {
            let BoundVars::Many(ls) = &b.vars else { return None };
            let Node::Lit(v) = s else { return None };
            let elems: Vec<Value> = match v {
                Value::Interval(lo, hi) => {
                    let len = (*hi as i128 - *lo as i128 + 1).max(0);
                    if len > MAX_UNROLL as i128 {
                        return None;
                    }
                    (*lo..=*hi).map(Value::Int).collect()
                }
                Value::Set(es) => {
                    if es.len() > MAX_UNROLL {
                        return None;
                    }
                    es.to_vec()
                }
                _ => return None,
            };
            for l in ls {
                total = total.checked_mul(elems.len())?;
                if total > MAX_UNROLL {
                    return None;
                }
                slots.push((*l, elems.clone()));
            }
        }
        if total == 0 {
            return self.node(Node::Lit(Value::Bool(!exists)));
        }
        let saved_nodes = self.nodes;
        let saved_slots = self.slots;
        let saved_quants = self.quants;
        let mut out = Vec::with_capacity(total);
        let mut idx = vec![0usize; slots.len()];
        loop {
            let inner = scope.extend_names(slots.iter().enumerate().map(|(k, (l, es))| (*l, Name::Lit(es[idx[k]].clone()))));
            let Some(n) = self.expr(body, &inner) else {
                self.nodes = saved_nodes;
                self.slots = saved_slots;
                self.quants = saved_quants;
                return None;
            };
            match n {
                Node::Lit(Value::Bool(b)) if b == exists => {
                    if out.is_empty() {
                        return self.node(Node::Lit(Value::Bool(exists)));
                    }
                    out.push(Node::Lit(Value::Bool(exists)));
                    return self.node(if exists { Node::Or(out) } else { Node::And(out) });
                }
                Node::Lit(Value::Bool(_)) => {}
                Node::Lit(_) => {
                    self.nodes = saved_nodes;
                    self.slots = saved_slots;
                    self.quants = saved_quants;
                    return None;
                }
                Node::And(inner) if !exists => out.extend(inner),
                Node::Or(inner) if exists => out.extend(inner),
                n => out.push(n),
            }
            // Advance odometer, first slot fastest (matching TLC's
            // `ContextEnumerator` and `Interp::for_each_binding`).
            let mut k = 0;
            loop {
                if k == slots.len() {
                    return match out.len() {
                        0 => self.node(Node::Lit(Value::Bool(!exists))),
                        1 if out[0].is_bool_guaranteed() => Some(out.pop().unwrap()),
                        _ => self.node(if exists { Node::Or(out) } else { Node::And(out) }),
                    };
                }
                idx[k] += 1;
                if idx[k] < slots[k].1.len() {
                    break;
                }
                idx[k] = 0;
                k += 1;
            }
        }
    }

    fn builtin(&mut self, op: B, args: &[Expr], scope: &Scope) -> Option<Node> {
        if self.ip.builtin_override(op).is_some() {
            return None;
        }
        let n = match (op, args) {
            (B::Len, [s]) if self.is_seq(s, scope) => Node::Len,
            (B::Domain, [s]) if self.is_seq(s, scope) => Node::Domain,
            (B::Implies, [a, b]) => match self.expr(a, scope)? {
                Node::Lit(Value::Bool(false)) => Node::Lit(Value::Bool(true)),
                Node::Lit(Value::Bool(true)) => {
                    let b = self.expr(b, scope)?;
                    if b.is_bool_guaranteed() {
                        return Some(b);
                    }
                    Node::And(vec![b])
                }
                Node::Lit(_) => return None,
                a => Node::Implies(Box::new(a), Box::new(self.expr(b, scope)?)),
            },
            (
                B::Eq | B::Neq | B::Lt | B::Le | B::Gt | B::Ge | B::In | B::NotIn | B::Equiv | B::Plus | B::Minus | B::Mul | B::DotDot,
                [_, _],
            )
            | (B::Not | B::Neg, [_]) => {
                let ns = self.exprs(args, scope)?;
                if ns.iter().all(|n| matches!(n, Node::Lit(_))) {
                    let refs: Vec<&Value> = ns
                        .iter()
                        .map(|n| match n {
                            Node::Lit(v) => v,
                            _ => unreachable!(),
                        })
                        .collect();
                    if matches!(op, B::Eq | B::Neq | B::In | B::NotIn) && !self.charge_lit_work(&refs) {
                        return None;
                    }
                    Node::Lit(apply(self.ip, op, &refs)?)
                } else {
                    Node::Op(op, ns)
                }
            }
            _ => return None,
        };
        self.node(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn compile_filter_pred(body: &str, def_name: &str) -> Option<SeqPred> {
        compile_filter_pred_with_budget(body, def_name, MAX_CONST_TOTAL_WORK)
    }

    fn compile_filter_pred_with_budget(body: &str, def_name: &str, budget: usize) -> Option<SeqPred> {
        let dir = tlx_testkit::TempDir::new("seqfilter-compile");
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));
        let prog = tlx_sema::Program::load(&path, &[]).expect("load program");
        let ip = Interp::new(prog, Default::default()).expect("new interp");
        let def = ip.root_def(def_name).expect("root def");
        let DefKind::Op(expr) = &ip.prog.defs[def.idx()].kind else { panic!("expected Op") };
        let H::SetFilter { bound, pred } = &*expr.kind else { panic!("expected SetFilter") };
        SeqPred::compile_with_budget(&ip, &bound.vars, pred, &Env::default(), budget)
    }

    #[test]
    fn compiles_general_choose_and_recursive_const_helpers() {
        let spec = "\
EXTENDS Integers, FiniteSets, Sequences
RECURSIVE SumMin(_, _)
SumMin(f, S) ==
  IF S = {} THEN 0
  ELSE LET x == CHOOSE y \\in S : \\A z \\in S : y =< z
       IN  f[x] + SumMin(f, S \\ {x})
RECURSIVE SumSet(_)
SumSet(S) ==
  IF S = {} THEN 0
  ELSE LET x == CHOOSE y \\in S : y > 0 /\\ (\\A z \\in S : y >= z)
       IN  x + SumSet(S \\ {x})
PickPair == CHOOSE <<a, b>> \\in (1..3) \\X (1..3) : a < b /\\ a + b = 5
SmallPowerset == CHOOSE q \\in SUBSET (1..4) : Cardinality(q) = 4
F1 == {s \\in [1..4 -> 1..20] : SumMin(s, 1..4) = SumSet(1..4) + PickPair[1]}
F2 == {s \\in [1..4 -> 1..20] :
         LET RECURSIVE SumLocal(_, _)
             SumLocal(f, S) ==
               IF S = {} THEN 0
               ELSE LET IsMin(y) == \\A z \\in S : y =< z
                        x == CHOOSE y \\in S : IsMin(y)
                    IN  f[x] + SumLocal(f, S \\ {x})
         IN  SumSet({k \\in 1..6 : k % 2 = 0}) = SumLocal(s, {1, 3, 4})}
F3 == {s \\in [1..4 -> 1..20] :
         LET r == [a |-> 2, b |-> 5]
             r2 == [r EXCEPT !.a = @ + 1]
         IN  s[r2.a] + s[1] = r2.b + Cardinality((1..5) \\ {2, 4})}
F4 == {s \\in [1..3 -> 1..5] : s[1] \\in SmallPowerset}
";
        assert!(compile_filter_pred(spec, "F1").is_some(), "general CHOOSE + recursive SumSet must compile");
        assert!(compile_filter_pred(spec, "F2").is_some(), "LET RECURSIVE + parameterized LET must compile");
        assert!(compile_filter_pred(spec, "F3").is_some(), "constant record/EXCEPT/Cardinality must compile");
        assert!(compile_filter_pred(spec, "F4").is_some(), "small bounded SUBSET CHOOSE must compile");
    }

    #[test]
    fn declines_unbounded_speculative_const_work() {
        let spec = "\
EXTENDS Integers, FiniteSets
Nodes == 1..25
PickAll(S) == CHOOSE q \\in SUBSET S : Cardinality(q) = Cardinality(S)
Span(n) == 1..n
RECURSIVE Fib(_)
Fib(n) == IF n =< 1 THEN n ELSE Fib(n - 1) + Fib(n - 2)
PowersetGuard == {s \\in [1..2 -> 1..2] :
                    s[1] = 3 /\\ 1 \\in (CHOOSE q \\in SUBSET Nodes : Cardinality(q) = Cardinality(Nodes))}
HelperPowerset == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ 1 \\in PickAll(Nodes)}
LargeInterval == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (CHOOSE x \\in 1..1000000 : x = 999999) = 0}
ExpRecursion == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Fib(40)}
LargeSetMinus == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ 1 \\in ((1..1000000) \\ {2})}
HelperSpanLarge == {s \\in [1..2 -> 1..2] :
                      s[1] = 3 /\\ (\\A n \\in {10000000} : Cardinality(Span(n) \\ {1, 2}) > 0)}
LetSpanLarge == {s \\in [1..2 -> 1..2] :
                   s[1] = 3 /\\ (\\A n \\in {10000000} : LET x == Span(n) IN Cardinality(x \\ {1, 2}) > 0)}
ChooseSpanLarge == {s \\in [1..2 -> 1..2] :
                      s[1] = 3 /\\ (CHOOSE n \\in {10000000} : Cardinality(Span(n) \\ {1, 2}) > 0) = 10000000}
ChooseSpanSmall == {s \\in [1..2 -> 1..2] :
                      s[1] = 3 /\\ (CHOOSE n \\in {10} : Cardinality(Span(n) \\ {1, 2}) > 0) = 10}
HelperSpanSmall == {s \\in [1..2 -> 1..2] :
                      s[1] = 3 /\\ (\\A n \\in {10} : Cardinality(Span(n) \\ {1, 2}) > 0)}
BigPower == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] \\in SUBSET Nodes}
ExpLetChain == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (LET p1(x) == x + x p2(x) == p1(x) + p1(x + 1) p3(x) == p2(x) + p2(x + 1) p4(x) == p3(x) + p3(x + 1) p5(x) == p4(x) + p4(x + 1) p6(x) == p5(x) + p5(x + 1) p7(x) == p6(x) + p6(x + 1) p8(x) == p7(x) + p7(x + 1) p9(x) == p8(x) + p8(x + 1) p10(x) == p9(x) + p9(x + 1) p11(x) == p10(x) + p10(x + 1) p12(x) == p11(x) + p11(x + 1) IN p12(1) > 0)}
BigFcnSet == [1..2 -> 1..1000]
BigFcnSet6 == [1..6 -> 1..4]
WrappedBigFcnSet == {BigFcnSet6}
TupleBigFcnSet == <<BigFcnSet6>>
RecBigFcnSet == [a |-> BigFcnSet6]
BigProd == (1..1000) \\X (1..1000)
LazyEqInline == {s \\in [1..2 -> 1..2] :
                   s[1] = 3 /\\ ([1..2 -> 1..1000] = ((1..1000) \\X (1..1000)))}
LazyEqConstDefs == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (BigFcnSet = BigProd)}
LazySetEnumDefs == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] \\in {BigFcnSet, BigProd}}
LazyMemDef == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] \\in BigFcnSet}
LazyFcnSet6Eq == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = BigFcnSet6}
LazyFcnSet6IfEq == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (IF s[1] = 1 THEN BigFcnSet6 ELSE {}) = s[2]}
WrappedBigFcnSetMem == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] \\in WrappedBigFcnSet}
TupleBigFcnSetEq == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = TupleBigFcnSet}
RecBigFcnSetEq == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = RecBigFcnSet}
SmallLazyEq == {s \\in [1..2 -> 1..2] :
                  s[1] = 3 /\\ ([1..2 -> 1..4] = ((1..4) \\X (1..4)))}
SmallExceedsTightBudget == {s \\in [1..2 -> 1..2] :
                             s[1] = 3 /\\ 1 \\in (CHOOSE q \\in SUBSET (1..4) : Cardinality(q) = 4)}
";
        for name in [
            "PowersetGuard",
            "HelperPowerset",
            "LargeInterval",
            "ExpRecursion",
            "LargeSetMinus",
            "HelperSpanLarge",
            "LetSpanLarge",
            "ChooseSpanLarge",
            "BigPower",
            "ExpLetChain",
            "LazyEqInline",
            "LazyEqConstDefs",
            "LazySetEnumDefs",
            "LazyMemDef",
            "LazyFcnSet6Eq",
            "LazyFcnSet6IfEq",
            "WrappedBigFcnSetMem",
            "TupleBigFcnSetEq",
            "RecBigFcnSetEq",
        ] {
            assert!(compile_filter_pred(spec, name).is_none(), "{name}: unbounded speculative work must be declined");
        }
        assert!(
            compile_filter_pred(spec, "ChooseSpanSmall").is_some(),
            "small constant CHOOSE over Span(10) must fold under default budget"
        );
        assert!(
            compile_filter_pred_with_budget(spec, "ChooseSpanSmall", 8).is_none(),
            "tight work budget must decline CHOOSE over Span(10) \\ {{1, 2}}"
        );
        assert!(
            compile_filter_pred_with_budget(spec, "HelperSpanSmall", 8).is_none(),
            "tight work budget must decline Span(10) \\ {{1, 2}}"
        );
        assert!(
            compile_filter_pred_with_budget(spec, "SmallLazyEq", 20).is_none(),
            "tight work budget must decline lazy equality over 4x4 products"
        );
        assert!(
            compile_filter_pred_with_budget(spec, "SmallExceedsTightBudget", 16).is_none(),
            "tight work budget must decline even small powerset CHOOSE"
        );
        // Also pre-populate `const_cache` for `WrappedBigFcnSet` and bind it
        // directly in `Env` as `Binding::Val` so `Compiler::node` is exercised
        // via both `const_cache` and `Binding::Val` fast paths.
        let dir = tlx_testkit::TempDir::new("seqfilter-wrapped-cached");
        let path = dir.write("M.tla", &tlx_testkit::module("M", spec));
        let prog = tlx_sema::Program::load(&path, &[]).expect("load program");
        let ip = Interp::new(prog, Default::default()).expect("new interp");
        let wrapped_def = ip.root_def("WrappedBigFcnSet").expect("WrappedBigFcnSet");
        let wrapped_val = ip
            .eval(
                &Expr::new(H::Apply { op: OpRef::Def(wrapped_def), args: vec![] }, Default::default()),
                &Env::default(),
                &crate::eval::Ctx::NONE,
            )
            .expect("eval WrappedBigFcnSet");
        let f_def = ip.root_def("WrappedBigFcnSetMem").expect("WrappedBigFcnSetMem");
        let DefKind::Op(f_expr) = &ip.prog.defs[f_def.idx()].kind else { panic!("expected Op") };
        let H::SetFilter { bound, pred } = &*f_expr.kind else { panic!("expected SetFilter") };
        assert!(
            SeqPred::compile(&ip, &bound.vars, pred, &Env::default()).is_none(),
            "cached const_cache WrappedBigFcnSet must be declined"
        );
        let env_spec = "\
EXTENDS Integers
EnvWrap(w) == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] \\in w}
";
        let env_path = dir.write("E.tla", &tlx_testkit::module("E", env_spec));
        let env_prog = tlx_sema::Program::load(&env_path, &[]).expect("load env program");
        let env_ip = Interp::new(env_prog, Default::default()).expect("new env interp");
        let env_def = env_ip.root_def("EnvWrap").expect("EnvWrap");
        let param = env_ip.prog.defs[env_def.idx()].params[0];
        let DefKind::Op(env_expr) = &env_ip.prog.defs[env_def.idx()].kind else { panic!("expected Op") };
        let H::SetFilter { bound: env_bound, pred: env_pred } = &*env_expr.kind else { panic!("expected SetFilter") };
        let bound_env = Env::default().bind_val(param, wrapped_val);
        assert!(
            SeqPred::compile(&env_ip, &env_bound.vars, env_pred, &bound_env).is_none(),
            "pre-bound Binding::Val {{BigFcnSet}} must be declined"
        );
    }

    #[test]
    fn declines_string_creating_and_oversized_string_const_ops() {
        let big = "a".repeat(4097);
        let half = "b".repeat(2049);
        let spec = format!(
            "\
EXTENDS Integers, Sequences
Dup(x) == x \\o x
BigLitConcat == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Len(\"{big}\" \\o \"{big}\")}}
BigLitLen == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Len(\"{big}\")}}
HalfHelperConcat == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Len(Dup(\"{half}\"))}}
SmallLitConcat == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Len(\"probe\" \\o \"B\")}}
SmallHelperConcat == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Len(Dup(\"abc\"))}}
SmallStrTail == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Len(Tail(\"probe\"))}}
SmallStrSubSeq == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Len(SubSeq(\"probe\", 1, 3))}}
UnusedLetConcat == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (LET u == \"probe\" \\o \"B\" IN s[2] = 1)}}
SmallLitLen == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Len(\"abc\")}}
SmallTupleConcat == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Len(Dup(<<1, 2>>))}}
EnvConcat(x) == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ s[2] = Len(x \\o x)}}
"
        );
        for name in
            ["BigLitConcat", "BigLitLen", "HalfHelperConcat", "SmallLitConcat", "SmallHelperConcat", "SmallStrTail", "SmallStrSubSeq"]
        {
            assert!(compile_filter_pred(&spec, name).is_none(), "{name}: string-creating or oversized string op must be declined");
        }
        assert!(compile_filter_pred(&spec, "SmallLitLen").is_some(), "small non-creating string Len must still compile");
        assert!(compile_filter_pred(&spec, "SmallTupleConcat").is_some(), "small tuple concat via helper must still compile");
        // Unused LET containing string concat must not speculatively evaluate `u`;
        // whether declined or compiled without touching `u` it must not fail.
        let _ = compile_filter_pred(&spec, "UnusedLetConcat");

        let dir = tlx_testkit::TempDir::new("seqfilter-big-str");
        let path = dir.write("S.tla", &tlx_testkit::module("S", &spec));
        let prog = tlx_sema::Program::load(&path, &[]).expect("load");
        let ip = Interp::new(prog, Default::default()).expect("interp");
        let def = ip.root_def("EnvConcat").expect("EnvConcat");
        let param = ip.prog.defs[def.idx()].params[0];
        let DefKind::Op(expr) = &ip.prog.defs[def.idx()].kind else { panic!("expected Op") };
        let H::SetFilter { bound, pred } = &*expr.kind else { panic!("expected SetFilter") };
        for sample in [big.as_str(), half.as_str(), "ab"] {
            let env_str = Env::default().bind_val(param, Value::str(sample));
            assert!(
                SeqPred::compile(&ip, &bound.vars, pred, &env_str).is_none(),
                "Binding::Val string concat (len={}) must be declined",
                sample.len()
            );
        }
        let env_tuple = Env::default().bind_val(param, Value::tuple(vec![Value::Int(1), Value::Int(2)]));
        assert!(SeqPred::compile(&ip, &bound.vars, pred, &env_tuple).is_some(), "Binding::Val small tuple concat must still compile");
    }

    #[test]
    fn declines_quantified_collection_copies_over_helper_param() {
        let spec = "\
EXTENDS Integers, Sequences, FiniteSets
WideAppend(t) == \\A i \\in 1..300 : Len(Append(t, i)) > i
WideAppendUnroll(t) == \\A i \\in 1..50 : Len(Append(t, i)) > i
SmallAppend(t) == \\A i \\in 1..5 : Len(Append(t, i)) > i
WideExcept(t) == \\A i \\in 1..300 : [t EXCEPT ![1] = i][1] = i
WideSetEnum(t) == \\A i \\in 1..300 : Cardinality({t, {i}}) > 0
WideSetMap(t) == {[t EXCEPT ![1] = i] : i \\in 1..300} # {}
WideSetMapCard(t) == Cardinality({t : i \\in 1..500}) > 0
WideSetMapNonEmpty(t) == {t : i \\in 1..300} # {}
FAppend == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ WideAppend([j \\in 1..800 |-> j])}
FAppendUnroll == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ WideAppendUnroll([j \\in 1..800 |-> j])}
FSmall == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ SmallAppend([j \\in 1..4 |-> j])}
FExcept == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ WideExcept([j \\in 1..800 |-> j])}
FSetEnum == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ WideSetEnum([j \\in 1..800 |-> j])}
FSetMap == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ WideSetMap([j \\in 1..800 |-> j])}
FSetMapCard == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ WideSetMapCard([j \\in 1..800 |-> j])}
FSetMapNonEmpty == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ WideSetMapNonEmpty([j \\in 1..800 |-> j])}
";
        for name in ["FAppend", "FAppendUnroll", "FExcept", "FSetEnum", "FSetMap", "FSetMapCard"] {
            assert!(
                compile_filter_pred(spec, name).is_none(),
                "{name}: quantified copies/comparisons over large helper parameter must be declined"
            );
        }
        assert!(
            compile_filter_pred_with_budget(spec, "FSetMapNonEmpty", 2000).is_none(),
            "FSetMapNonEmpty: tight fuel budget must decline building 800-elem tuple + 300-elem lazy map"
        );
        assert!(compile_filter_pred(spec, "FSmall").is_some(), "small quantified Append over helper parameter must still compile");
    }

    #[test]
    fn declines_wide_lazy_domain_quantifier_materialization() {
        let spec = "\
EXTENDS Integers
WideFcnQuant == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (\\A f \\in [1..10 -> 1..2] : TRUE)}
WideSubsetQuant == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (\\A q \\in SUBSET (1..10) : TRUE)}
SmallFcnQuant == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (\\A f \\in [1..2 -> 1..2] : TRUE)}
";
        assert!(compile_filter_pred(spec, "WideFcnQuant").is_none(), "wide lazy FcnSet quantifier must be declined");
        assert!(compile_filter_pred(spec, "WideSubsetQuant").is_none(), "wide lazy SUBSET quantifier must be declined");
        assert!(compile_filter_pred(spec, "SmallFcnQuant").is_some(), "small two-slot FcnSet quantifier must still compile");
    }

    #[test]
    fn carries_probed_subexpr_eval_work_into_enclosing_quantifier() {
        let spec = "\
EXTENDS Integers
WideEq(limit) == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (\\A i \\in 1..300 : (i > 0) = (\\A j \\in 1..300 : j <= limit))}
WideChooseEq(limit) == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (CHOOSE b \\in {TRUE} : \\A i \\in 1..300 : (i > 0) = (\\A j \\in 1..300 : j <= limit))}
WideBound(limit) == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (\\A i \\in 1..300 : \\A k \\in {x \\in 1..limit : x = 1} : k > 0)}
WideLet(limit) == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (\\A i \\in 1..300 : (LET b == (\\A j \\in 1..300 : j <= limit) IN b /\\ i > 0))}
SmallEq(limit) == {s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (\\A i \\in 1..3 : (i > 0) = (\\A j \\in 1..3 : j <= limit))}
";
        let dir = tlx_testkit::TempDir::new("seqfilter-probed-work");
        let path = dir.write("P.tla", &tlx_testkit::module("P", spec));
        let prog = tlx_sema::Program::load(&path, &[]).expect("load");
        let ip = Interp::new(prog, Default::default()).expect("interp");

        let compile_with_limit = |name: &str, limit: i64| {
            let def = ip.root_def(name).expect(name);
            let param = ip.prog.defs[def.idx()].params[0];
            let DefKind::Op(expr) = &ip.prog.defs[def.idx()].kind else { panic!("expected Op") };
            let H::SetFilter { bound, pred } = &*expr.kind else { panic!("expected SetFilter") };
            let env = Env::default().bind_val(param, Value::Int(limit));
            SeqPred::compile(&ip, &bound.vars, pred, &env)
        };

        // Speculative delegation must decline all three wide quantifiers (if
        // compiled as a runtime `Node::Quant` behind `s[1] = 3`, `quants` stays
        // >= 1 rather than folding the 1..300 quantifier at compile time).
        for name in ["WideEq", "WideBound", "WideLet"] {
            if let Some(pred) = compile_with_limit(name, 300) {
                assert!(pred.quants >= 1, "{name} must not speculatively fold the 1..300 quantifier");
            }
        }
        assert!(
            compile_with_limit("WideChooseEq", 300).is_none(),
            "WideChooseEq: speculative delegation must decline probed quantifier inside CHOOSE"
        );
        let small = compile_with_limit("SmallEq", 3).expect("small control must still compile");
        assert_eq!(small.quants, 0, "small control quantifier must still fold at compile time");
    }

    #[test]
    fn refuses_effectful_or_failing_const_subtrees() {
        let spec = "\
EXTENDS Integers, TLC
BadChoose == {s \\in [1..2 -> 1..4] : s[1] = (CHOOSE x \\in 1..3 : x > 10)}
BadDiv == {s \\in [1..2 -> 1..4] : s[1] = (1 \\div 0)}
EffectPrint == {s \\in [1..2 -> 1..4] : s[1] = IF PrintT(\"x\") THEN 1 ELSE 2}
EffectReg == {s \\in [1..2 -> 1..4] : s[1] = IF TLCSet(1, 1) THEN 1 ELSE 2}
";
        assert!(compile_filter_pred(spec, "BadChoose").is_none(), "failing CHOOSE must fall back");
        assert!(compile_filter_pred(spec, "BadDiv").is_none(), "failing constant div-by-zero must fall back");
        assert!(compile_filter_pred(spec, "EffectPrint").is_none(), "PrintT must not be evaluated at compile time");
        assert!(compile_filter_pred(spec, "EffectReg").is_none(), "TLCSet must not be evaluated at compile time");
    }

    #[test]
    fn declines_unbounded_replace_all_and_exponential_dag_equality() {
        let t32 = format!("<<{}>>", (1..=32).map(|i| i.to_string()).collect::<Vec<_>>().join(", "));
        let dag = |p: &str, rec: bool| {
            (1..=6)
                .map(|i| {
                    let prev = if i == 1 { "1".to_string() } else { format!("{p}{}", i - 1) };
                    if rec {
                        let fs = (1..=8).map(|k| format!("k{k} |-> {prev}")).collect::<Vec<_>>().join(", ");
                        format!("{p}{i} == [{fs}]")
                    } else {
                        format!("{p}{i} == <<{}>>", vec![prev; 8].join(", "))
                    }
                })
                .collect::<Vec<_>>()
                .join(" ")
        };
        let (ta, tb, ra, rb) = (dag("a", false), dag("b", false), dag("a", true), dag("b", true));
        let spec = format!(
            "\
EXTENDS Integers, Sequences, SequencesExt, FiniteSets, TLCExt, Graphs
Hash(x) == TLCFP(x)
ReplaceInterleaveLarge == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ Len(ReplaceAllSubSeqs({t32}, <<>>, ReplaceAllSubSeqs({t32}, <<>>, {t32}))) > 0}}
ReplaceGreedyLarge == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ Len(ReplaceAllSubSeqs({t32}, <<1>>, [i \\in 1..200 |-> 1])) > 0}}
ReplaceSmall == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ Len(ReplaceAllSubSeqs(<<9>>, <<1>>, <<1, 2, 1>>)) = 3 /\\ Len(ReplaceAllSubSeqs(<<9>>, <<>>, <<1, 2>>)) = 5}}
ExpTupleEq == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (LET {ta} {tb} IN a6 = b6)}}
ExpRecordEq == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (LET {ra} {rb} IN a6 = b6)}}
ExpSetCmp == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (LET {ta} {tb} IN Cardinality({{a6, b6}}) = 1)}}
ExpTlcfp == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (LET {ta} IN TLCFP(a6) = 0)}}
HashLargeInterval == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ Hash(1..1000000) = 0}}
HashExpTuple == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (LET {ta} IN Hash(a6) = 0)}}
HashSmall == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ Hash(<<1, 2>>) = TLCFP(<<1, 2>>)}}
SmallNestedEq == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ (LET a1 == <<1, 2>> a2 == <<a1, a1>> b1 == <<1, 2>> b2 == <<b1, b1>> IN a2 = b2)}}
GraphLookupVal == AreConnectedIn({{i : i \\in 1..296}}, 1..296, [node |-> {{1..296}}, edge |-> {{}}])
GraphLookupFuel == {{s \\in [1..2 -> 1..2] : s[1] = 3 /\\ AreConnectedIn({{i : i \\in 1..296}}, 1..296, [node |-> {{1..296}}, edge |-> {{}}])}}
"
        );
        for name in [
            "ReplaceInterleaveLarge",
            "ReplaceGreedyLarge",
            "ExpTupleEq",
            "ExpRecordEq",
            "ExpSetCmp",
            "ExpTlcfp",
            "HashLargeInterval",
            "HashExpTuple",
        ] {
            assert!(compile_filter_pred(&spec, name).is_none(), "{name}: unbounded speculative op must be declined");
        }
        assert!(compile_filter_pred(&spec, "ReplaceSmall").is_some(), "small ReplaceAllSubSeqs must fold");
        assert!(compile_filter_pred(&spec, "SmallNestedEq").is_some(), "small nested tuple equality must fold");
        assert!(compile_filter_pred(&spec, "HashSmall").is_some(), "small helper TLCFP must fold");
        // Prepared-key HashMap lookup under tight fuel must never panic on Ord::cmp,
        // while unbudgeted evaluation succeeds and returns TRUE.
        let _ = compile_filter_pred(&spec, "GraphLookupFuel");
        let dir = tlx_testkit::TempDir::new("seqfilter-graph-lookup");
        let path = dir.write("G.tla", &tlx_testkit::module("G", &spec));
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).expect("load"), Default::default()).expect("interp");
        let def = ip.root_def("GraphLookupVal").expect("GraphLookupVal");
        let call = Expr::new(H::Apply { op: OpRef::Def(def), args: vec![] }, Default::default());
        assert_eq!(ip.eval(&call, &Env::default(), &crate::eval::Ctx::NONE).expect("unbudgeted graph lookup"), Value::TRUE);
    }
}
