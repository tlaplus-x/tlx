//! Expression transfer rules: the shape of every expression kind, the
//! binders they introduce, and the constant reads they record as atoms.

use std::collections::BTreeMap;
use std::sync::Arc;

use tlx_sema::hir::*;
use tlx_value::{Sym, SymAtom, Value};

use super::super::shape::{self, Lit, OpVal, Sh, ALL};
use super::{choices::unique_choice, Analyzer, Arg, Atom, AtomKey};
use crate::env::Env;
use crate::interp::ConstVal;

impl<'a> Analyzer<'a> {
    pub(super) fn expr(&mut self, e: &Expr) -> Sh {
        self.steps += 1;
        if self.steps > super::MAX_STEPS {
            self.overflow = true;
        }
        if self.overflow {
            return Sh::any(ALL);
        }
        match &*e.kind {
            ExprKind::Num(_) | ExprKind::BigNum(_) => Sh::plain_int(),
            ExprKind::Decimal(_) | ExprKind::Bool(_) => Sh::plain(),
            ExprKind::Str(s) => self.str_lit(s, e.span),
            // Synthesized by certified normalization or temporal atom reification:
            // record any moved atoms as pinned values so non-equivariant atoms fail early.
            ExprKind::CfgLiteral(v) => match crate::interp::cfg_value(v) {
                Ok(val) => {
                    let name = val.to_string();
                    self.atom(AtomKey::CfgLit(val.clone()), &val, &name, e.span)
                }
                Err(_) => {
                    self.breaker(ALL, "cfg literal", e.span);
                    Sh::any(ALL)
                }
            },
            ExprKind::Var(v) => self.vars[v.idx()].clone(),
            ExprKind::InstVar { subst, .. } => self.expr(subst),
            ExprKind::Const(c) => self.constant(*c, e.span),
            ExprKind::Local(l) => match self.local(*l) {
                Some(a) => a.sh.clone(),
                None => Sh::any(ALL),
            },
            ExprKind::Apply { op, args } => self.apply(op, args, e.span),
            ExprKind::Builtin { op, args } => self.builtin_expr(*op, args, e.span),
            ExprKind::OpArg(r) => self.op_ref(r, e.span),
            ExprKind::Lambda { .. } => Sh::op(OpVal::Lambda(e.clone())),
            ExprKind::And(es) | ExprKind::Or(es) => self.and_or(es),
            ExprKind::Quant { bounds, body, .. } => self.quant(bounds, body),
            ExprKind::QuantUnbounded { vars, body, .. } | ExprKind::TemporalQuant { vars, body, .. } => self.quant_unbounded(vars, body),
            ExprKind::Choose { vars, set, body } => self.choose(e, vars, set, body),
            ExprKind::If { cond, then, els } => self.ite(cond, then, els, e.span),
            ExprKind::Case { arms, other } => self.case(arms, other, e.span),
            ExprKind::Let { body, .. } => self.expr(body),
            ExprKind::SetEnum(es) => self.set_enum(es, e.span),
            ExprKind::SetFilter { bound, pred } => self.set_filter(bound, pred),
            ExprKind::SetMap { expr, bounds } => self.set_map(expr, bounds),
            ExprKind::Tuple(es) => Sh::tup(es.iter().map(|x| self.expr(x)).collect()),
            ExprKind::FnConstruct { bounds, body } => self.fn_construct(bounds, body),
            ExprKind::FnApp { func, args } => self.fn_app(func, args, e.span),
            ExprKind::FnSet { domain, range } => self.fn_set(domain, range),
            ExprKind::Record(fs) => self.record(fs, e.span),
            ExprKind::RecordSet(fs) => self.record_set(fs, e.span),
            ExprKind::Field { record, field } => {
                self.check_record_field(field, e.span);
                self.expr(record).field(field)
            }
            ExprKind::Except { base, updates } => self.except(base, updates, e.span),
            ExprKind::At => self.at.last().cloned().unwrap_or_else(|| Sh::any(ALL)),
            ExprKind::BoxAction { action, sub } | ExprKind::AngleAction { action, sub } => self.action(action, sub),
            // Fairness only concerns liveness, which auto symmetry leaves out.
            ExprKind::Fairness { .. } => Sh::plain(),
        }
    }

    fn str_lit(&mut self, s: &str, span: Span) -> Sh {
        if self.string_mask == 0 {
            return Sh::plain();
        }
        let sym = Sym::new(s);
        if (self.mask_of)(SymAtom::Str(sym)) != 0 {
            let v = Value::Str(sym);
            let name = v.to_string();
            self.atom(AtomKey::StrLit(sym), &v, &name, span)
        } else {
            Sh::plain()
        }
    }

    fn check_record_field(&mut self, field: &str, span: Span) {
        if self.string_mask != 0 {
            let m = (self.mask_of)(SymAtom::Str(Sym::new(field)));
            self.breaker(m, format!("record field .{field}"), span);
        }
    }

    /// `And`/`Or`: analyze every operand; the result does not depend on the
    /// order of the model values.
    fn and_or(&mut self, es: &[Expr]) -> Sh {
        for x in es {
            self.expr(x);
        }
        Sh::plain()
    }

    /// A bounded quantifier: bind its variables for the body.
    fn quant(&mut self, bounds: &[Bound], body: &Expr) -> Sh {
        let mark = self.locals.len();
        for b in bounds {
            self.bind(b);
        }
        self.expr(body);
        self.locals.truncate(mark);
        Sh::plain()
    }

    /// An unbounded or temporal quantifier: every variable may hold
    /// anything.
    fn quant_unbounded(&mut self, vars: &[LocalId], body: &Expr) -> Sh {
        let mark = self.locals.len();
        for v in vars {
            self.locals.push((*v, Arg::of(Sh::any(ALL))));
        }
        self.expr(body);
        self.locals.truncate(mark);
        Sh::plain()
    }

    /// `CHOOSE`: the result is the projected element; a candidate set with
    /// more than one element that no fold makes unique breaks the symmetry.
    fn choose(&mut self, e: &Expr, vars: &BoundVars, set: &Option<Expr>, body: &Expr) -> Sh {
        let mark = self.locals.len();
        let result = match set {
            Some(set) => {
                let el = self.expr(set).elems();
                self.bind_vars(vars, &el);
                self.expr(body);
                let m = el.mask();
                if m != 0 && !unique_choice(vars, set, body) && !self.folds.contains(&(Arc::as_ptr(&e.kind) as usize)) {
                    self.breaker(m, "CHOOSE", e.span);
                }
                el
            }
            None => {
                for v in vars.locals() {
                    self.locals.push((*v, Arg::of(Sh::any(ALL))));
                }
                self.expr(body);
                // (Evaluating an unbounded CHOOSE is an error.)
                Sh::default()
            }
        };
        self.locals.truncate(mark);
        result
    }

    /// `IF`/`THEN`/`ELSE`: the join of both branches.
    fn ite(&mut self, cond: &Expr, then: &Expr, els: &Expr, span: Span) -> Sh {
        self.expr(cond);
        let a = self.expr(then);
        let b = self.expr(els);
        self.check_int_compat(&a, &b, "IF", span);
        a.join(&b)
    }

    /// `CASE`: the join of every arm and the `OTHER` branch.
    fn case(&mut self, arms: &[(Expr, Expr)], other: &Option<Expr>, span: Span) -> Sh {
        let mut r = Sh::default();
        for (g, v) in arms {
            self.expr(g);
            let sv = self.expr(v);
            self.check_int_compat(&r, &sv, "CASE", span);
            r = r.join(&sv);
        }
        if let Some(o) = other {
            let so = self.expr(o);
            self.check_int_compat(&r, &so, "CASE", span);
            r = r.join(&so);
        }
        r
    }

    /// A set enumeration: the join of its elements.
    fn set_enum(&mut self, es: &[Expr], span: Span) -> Sh {
        let mut r = Sh::default();
        for x in es {
            let sx = self.expr(x);
            self.check_int_compat(&r, &sx, "set", span);
            r = r.join(&sx);
        }
        Sh::set(r)
    }

    /// `{ x \in S : p }`: the shape of `S`'s elements, bound for `p`.
    fn set_filter(&mut self, bound: &Bound, pred: &Expr) -> Sh {
        let mark = self.locals.len();
        let el = self.bind(bound);
        self.expr(pred);
        self.locals.truncate(mark);
        Sh::set(el)
    }

    /// `{ e : b }`: `e`'s shape over the bounds' elements.
    fn set_map(&mut self, expr: &Expr, bounds: &[Bound]) -> Sh {
        let mark = self.locals.len();
        for b in bounds {
            self.bind(b);
        }
        let r = self.expr(expr);
        self.locals.truncate(mark);
        Sh::set(r)
    }

    /// `[ b |-> e ]`: a function over the bounds' domain with `e`'s range.
    fn fn_construct(&mut self, bounds: &[Bound], body: &Expr) -> Sh {
        let mark = self.locals.len();
        let dom = self.bind_domain(bounds);
        let r = self.expr(body);
        self.locals.truncate(mark);
        Sh::fcn(dom, r)
    }

    /// `f[a]`: indexing a function (a tuple index, otherwise its range).
    fn fn_app(&mut self, func: &Expr, args: &[Expr], span: Span) -> Sh {
        let f = self.expr(func);
        let mut arg_shs: Vec<Sh> = args.iter().map(|a| self.expr(a)).collect();
        if self.string_mask != 0 {
            self.breaker(f.scalar_mask() & self.string_mask, "string indexing", span);
        }
        if self.int_mask != 0 {
            let key_sh = if arg_shs.len() == 1 { arg_shs.pop().unwrap() } else { Sh::tup(arg_shs) };
            self.check_int_compat(&f.dom(), &key_sh, "indexing", span);
        }
        if args.len() == 1 {
            f.apply(Lit::of(&args[0]).as_ref())
        } else {
            f.range()
        }
    }

    /// `[ D -> R ]`: the set of functions from `D` to `R`.
    fn fn_set(&mut self, domain: &Expr, range: &Expr) -> Sh {
        let d = self.expr(domain).elems();
        let r = self.expr(range).elems();
        Sh::set(Sh::fcn(d, r))
    }

    /// `[ a |-> e, .. ]`: a record whose fields take the fields' shapes.
    fn record(&mut self, fs: &[(Arc<str>, Expr)], span: Span) -> Sh {
        let mut m = BTreeMap::new();
        for (k, x) in fs {
            self.check_record_field(k, span);
            let s = self.expr(x);
            m.insert(k.clone(), s);
        }
        Sh::rec(m)
    }

    /// `[ a : S, .. ]`: the set of records over the fields' elements.
    fn record_set(&mut self, fs: &[(Arc<str>, Expr)], span: Span) -> Sh {
        let mut m = BTreeMap::new();
        for (k, x) in fs {
            self.check_record_field(k, span);
            let s = self.expr(x).elems();
            m.insert(k.clone(), s);
        }
        Sh::set(Sh::rec(m))
    }

    /// `[ f EXCEPT !.k = v ]`: apply the updates to the base value.
    fn except(&mut self, base: &Expr, updates: &[(Vec<ExceptKey>, Expr)], span: Span) -> Sh {
        let mut b = self.expr(base);
        for (keys, v) in updates {
            b = self.update(&b, keys, v, span);
        }
        b
    }

    /// `[A]_v` / `<A>_v`: an action and its subscript.
    fn action(&mut self, action: &Expr, sub: &Expr) -> Sh {
        self.expr(action);
        self.expr(sub);
        Sh::plain()
    }

    /// Bind the variables of `b` to the elements of its set; their shape.
    fn bind(&mut self, b: &Bound) -> Sh {
        let el = self.expr(&b.set).elems();
        self.bind_vars(&b.vars, &el);
        el
    }

    fn bind_vars(&mut self, vars: &BoundVars, el: &Sh) {
        match vars {
            BoundVars::Many(ids) => {
                for id in ids {
                    self.locals.push((*id, Arg::of(el.clone())));
                }
            }
            BoundVars::Tuple(ids) => {
                for (i, id) in ids.iter().enumerate() {
                    self.locals.push((*id, Arg::of(el.index(i as i128 + 1))));
                }
            }
        }
    }

    /// Bind the variables of a function's bounds; the shape of its domain
    /// elements (tuples for several variables).
    pub(super) fn bind_domain(&mut self, bounds: &[Bound]) -> Sh {
        let mut parts = Vec::new();
        for b in bounds {
            let el = self.bind(b);
            match &b.vars {
                BoundVars::Many(ids) => parts.extend(ids.iter().map(|_| el.clone())),
                BoundVars::Tuple(_) => parts.push(el),
            }
        }
        if parts.len() == 1 {
            parts.pop().unwrap()
        } else {
            Sh::tup(parts)
        }
    }

    fn update(&mut self, b: &Sh, keys: &[ExceptKey], v: &Expr, span: Span) -> Sh {
        let Some((k, rest)) = keys.split_first() else {
            self.at.push(b.clone());
            let r = self.expr(v);
            self.at.pop();
            return r;
        };
        match k {
            ExceptKey::Field(f) => {
                self.check_record_field(f, span);
                let lit = Lit::Str(f.clone());
                let inner = self.update(&b.field(f), rest, v, span);
                b.with_entry(&Sh::plain(), Some(&lit), &inner)
            }
            ExceptKey::Index(ix) => {
                let mut ks: Vec<Sh> = ix.iter().map(|x| self.expr(x)).collect();
                let (ksh, lit) = if ks.len() == 1 { (ks.pop().unwrap(), Lit::of(&ix[0])) } else { (Sh::tup(ks), None) };
                self.check_int_compat(&b.dom(), &ksh, "EXCEPT indexing", span);
                let old = b.apply(lit.as_ref());
                let inner = self.update(&old, rest, v, span);
                self.check_int_compat(&old, &inner, "EXCEPT update", span);
                b.with_entry(&ksh, lit.as_ref(), &inner)
            }
        }
    }

    fn constant(&mut self, c: ConstId, span: Span) -> Sh {
        let ip = self.ip;
        let name = &ip.prog.consts[c.idx()].name;
        match &ip.consts[c.idx()] {
            Some(ConstVal::Value(v)) => self.atom(AtomKey::Const(c), v, name, span),
            Some(ConstVal::Def(d)) => self.apply_def(*d, Vec::new(), span),
            Some(ConstVal::Op(r)) => self.apply_ref(r, Vec::new(), span),
            Some(ConstVal::Table(rows)) => self.table(c, rows, span),
            None => {
                self.breaker(ALL, format!("the constant {name} without a value"), span);
                Sh::any(ALL)
            }
        }
    }

    /// An operator constant given by its values (`F(1) = a` in the cfg):
    /// an atom, the set of its rows.
    pub(super) fn table(&mut self, c: ConstId, rows: &[(Vec<Value>, Value)], span: Span) -> Sh {
        let name = self.ip.prog.consts[c.idx()].name.to_string();
        let rows: Vec<Value> = rows.iter().map(|(a, v)| Value::tuple(vec![Value::tuple(a.clone()), v.clone()])).collect();
        match Value::set_from(rows) {
            Ok(set) => self.atom(AtomKey::Const(c), &set, &name, span).elems().index(2),
            Err(_) => {
                self.breaker(ALL, format!("the operator constant {name}"), span);
                Sh::any(ALL)
            }
        }
    }

    pub(super) fn atom(&mut self, key: AtomKey, v: &Value, name: &str, span: Span) -> Sh {
        if self.string_mask != 0 {
            let field_mask = shape::record_field_mask(v, self.mask_of);
            self.breaker(field_mask, format!("record field name in {name}"), span);
        }
        let (sh, layout) = match shape::of_value_with_ints(v, self.mask_of, self.string_mask, self.int_cands) {
            Some(pair) => pair,
            None => {
                self.breaker(ALL, format!("the value of {name}"), span);
                return Sh::any(ALL);
            }
        };
        if sh.mask() != 0 && self.atom_keys.insert(key.clone()) {
            let at = matches!(key, AtomKey::StrLit(_) | AtomKey::CfgLit(_)).then_some(span);
            let value = materialize_int_interval(v, &layout);
            self.atoms.push(Atom { value, layout, name: name.to_string(), at });
        }
        sh
    }

    /// A 0-ary constant-level definition: an atom, its value (`None` if
    /// it cannot be evaluated or shaped: then its body is analyzed).
    pub(super) fn const_def(&mut self, d: DefId) -> Option<Sh> {
        let def = &self.ip.prog.defs[d.idx()];
        if let Some((r, field_mask)) = self.const_defs.get(&d) {
            // (Recorded as an atom when first evaluated; re-emit any record-field
            // breaker because `self.breakers` is cleared at the start of each pass.)
            let (r, field_mask) = (r.clone(), *field_mask);
            self.breaker(field_mask, format!("record field name in {}", def.name), def.span);
            return r;
        }
        if let Some((bit, elems)) = self.int_def_cands.get(&d) {
            let sh = Sh::set(Sh::scalar(*bit));
            let layout = tlx_value::ScalarsetLayout::Set(Box::new(tlx_value::ScalarsetLayout::IntKey));
            if self.atom_keys.insert(AtomKey::Def(d)) {
                if let Ok(val) = Value::set_from(elems.clone()) {
                    self.atoms.push(Atom { value: val, layout, name: def.name.to_string(), at: Some(def.span) });
                }
            }
            self.const_defs.insert(d, (Some(sh.clone()), 0));
            return Some(sh);
        }
        // If a derived 0-ary constant definition (e.g. `PMsg == [sndr: Proc, ...]`)
        // transitively references an `Int` scalarset candidate, analyze its HIR body
        // structurally rather than evaluating to a flat `Value` so `IntKey` vs
        // `PlainInt` positions stay separated.
        if (!self.int_def_cands.is_empty() || !self.int_const_cands.is_empty())
            && super::super::def_uses_int_cand(self.ip, d, self.int_def_cands, self.int_const_cands)
        {
            self.const_defs.insert(d, (None, 0));
            return None;
        }
        let ip = self.ip;
        let e = Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: Vec::new() }, def.span);
        let (r, field_mask) = match ip.eval_pure_bounded(&e, &Env::default(), crate::Interp::CONST_FOLD_EVAL_FUEL) {
            Ok(v) => {
                let field_mask = if self.string_mask != 0 { shape::record_field_mask(&v, self.mask_of) } else { 0 };
                self.breaker(field_mask, format!("record field name in {}", def.name), def.span);
                let cands = if matches!(v, Value::Interval(..)) { self.cfg_int_cands } else { self.int_cands };
                let sh = match shape::of_value_with_ints(&v, self.mask_of, self.string_mask, cands) {
                    Some((sh, layout)) => {
                        if sh.mask() != 0 && self.atom_keys.insert(AtomKey::Def(d)) {
                            let value = materialize_int_interval(&v, &layout);
                            self.atoms.push(Atom { value, layout, name: def.name.to_string(), at: Some(def.span) });
                        }
                        Some(sh)
                    }
                    None => None,
                };
                (sh, field_mask)
            }
            Err(_) => (None, 0),
        };
        self.const_defs.insert(d, (r.clone(), field_mask));
        r
    }

    fn op_ref(&mut self, r: &OpRef, span: Span) -> Sh {
        let ip = self.ip;
        match r {
            OpRef::Def(d) => Sh::op(OpVal::Def(ip.redirect_def(*d))),
            OpRef::Builtin(b) => match ip.builtin_override(*b) {
                Some(d) => Sh::op(OpVal::Def(ip.redirect_def(d))),
                None => Sh::op(OpVal::Builtin(*b)),
            },
            OpRef::Param(l) => self.local(*l).map(|a| a.sh.clone()).unwrap_or_else(|| Sh::any(ALL)),
            OpRef::Const(c) => match &ip.consts[c.idx()] {
                Some(ConstVal::Op(r)) => self.op_ref(r, span),
                Some(ConstVal::Def(d)) => Sh::op(OpVal::Def(ip.redirect_def(*d))),
                _ => {
                    let name = &ip.prog.consts[c.idx()].name;
                    self.breaker(ALL, format!("the operator constant {name} passed as an argument"), span);
                    Sh::any(ALL)
                }
            },
        }
    }
}

/// Materialize `Value::Interval(lo, hi)` into an explicit `Value::Set` when its
/// `ScalarsetLayout` marks elements as `IntKey`, so `fixed_by_with_layout` and
/// `permute_shared_with_layout` inspect its elements uniformly.
fn materialize_int_interval(v: &Value, layout: &tlx_value::ScalarsetLayout) -> Value {
    if !layout.has_int_key() {
        return v.clone();
    }
    match v {
        Value::Interval(lo, hi) if *lo <= *hi => {
            if let (Ok(lo32), Ok(hi32)) = (i32::try_from(*lo), i32::try_from(*hi)) {
                let len = i128::from(hi32) - i128::from(lo32) + 1;
                if (2..=super::super::product::MAX_KEYS as i128).contains(&len) {
                    if let Ok(set) = Value::set_from((lo32..=hi32).map(|n| Value::Int(i64::from(n))).collect()) {
                        return set;
                    }
                }
            }
            v.clone()
        }
        _ => v.clone(),
    }
}
