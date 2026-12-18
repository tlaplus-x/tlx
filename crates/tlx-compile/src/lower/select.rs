//! Selecting parts of values: function application, record fields
//! (including unions of records), `EXCEPT`, and sequence operators on
//! encoded values. Projections of literals (`<<a, b>>[1]`, `[f |-> e].f`,
//! also behind definitions and by-name arguments) select the component
//! expression without building the literal.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, ExprKind as H};
use tlx_value::{Sym, Value};

use super::*;

/// Outcome of statically looking up a constant key in a fixed-domain shape
/// (`Tuple`, `Record`, or `Fcn`), without forcing lazy values during lowering.
enum ConstKeyLookup {
    /// Key is in the domain at slot `pos` under every permitted witness.
    InDomain(usize),
    /// Key is comparable/admitted and outside the domain under every permitted
    /// witness (`apply` fails; `EXCEPT` leaves the value unchanged).
    Absent,
    /// Key triggers a TLC type or comparison error under every permitted
    /// witness (both `apply` and `EXCEPT` fail).
    TypeError,
    /// Only for `FcnWitness::Dynamic` when `k` is absent: the enumerated
    /// witness and canonical witness disagree on whether `k` is rejected.
    DynamicAbsent { enum_ok: bool },
    /// Do not decide statically (e.g. `k` contains a lazy value or oversized
    /// interval that setup must not force): defer to runtime.
    Defer,
}

/// Static lookup of constant key `k` in a `Shape::Fcn` domain under `witness`,
/// delegating TLC's lookup schedule to `tlx_value::ops::fcn_domain_index`.
fn lookup_fcn_const_key(dom: &[Value], witness: tlx_layout::FcnWitness, k: &Value) -> ConstKeyLookup {
    use tlx_layout::FcnWitness as W;
    use tlx_value::plan::Witness;

    if !tlx_value::order::self_comparison_is_inert(k) {
        return ConstKeyLookup::Defer;
    }
    let from_result = |res: tlx_value::Result<Option<usize>>| match res {
        Ok(Some(pos)) => ConstKeyLookup::InDomain(pos),
        Ok(None) => ConstKeyLookup::Absent,
        Err(_) => ConstKeyLookup::TypeError,
    };
    match witness {
        W::Interval => from_result(tlx_value::ops::fcn_domain_index(dom, Witness::Interval, k)),
        W::Enumerated => from_result(tlx_value::ops::fcn_domain_index(dom, Witness::Enumerated, k)),
        W::Dynamic => {
            let enum_res = tlx_value::ops::fcn_domain_index(dom, Witness::Enumerated, k);
            if let Ok(Some(pos)) = enum_res {
                return ConstKeyLookup::InDomain(pos);
            }
            let enum_ok = enum_res.is_ok();
            let canon_w = Witness::canonical_of_sorted_keys(dom.iter());
            let canon_ok = if canon_w == Witness::Enumerated { enum_ok } else { canon_w.key_type().admits(k) };
            match (enum_ok, canon_ok) {
                (true, true) => ConstKeyLookup::Absent,
                (false, false) => ConstKeyLookup::TypeError,
                (enum_ok, _) => ConstKeyLookup::DynamicAbsent { enum_ok },
            }
        }
    }
}

/// Static lookup of constant key `k` in a fixed-domain shape (`Tuple`,
/// `Record`, or `Fcn`), or `None` for other shapes.
fn lookup_const_key(shape: &Shape, k: &Value) -> Option<ConstKeyLookup> {
    match shape {
        Shape::Tuple(es) => Some(match k {
            Value::Int(i) if *i >= 1 && (*i as usize) <= es.len() => ConstKeyLookup::InDomain(*i as usize - 1),
            Value::Int(_) => ConstKeyLookup::Absent,
            _ => ConstKeyLookup::TypeError,
        }),
        Shape::Record(fs) => Some(match k {
            Value::Str(n) => match fs.iter().position(|(f, _)| f == n) {
                Some(pos) => ConstKeyLookup::InDomain(pos),
                None => ConstKeyLookup::Absent,
            },
            _ => ConstKeyLookup::TypeError,
        }),
        Shape::Fcn { dom, witness, .. } => Some(lookup_fcn_const_key(dom, *witness, k)),
        _ => None,
    }
}

/// How an argument selects a slot of an encoded function/tuple/record.
#[derive(Clone)]
pub(super) enum Sel {
    /// A fixed word or bitfield location.
    Loc(FieldLoc),
    /// A computed slot (with homogeneous `SlotLayout`).
    Index(IndexMap, SlotLayout),
    /// A slot at a computed position (an unboxed integer, -1 = not in the
    /// domain) among `n` slots of homogeneous `SlotLayout`.
    Pos(Expr, u32, SlotLayout),
}

impl Lowerer<'_> {
    /// `r.field`.
    pub(super) fn typed_field(&mut self, record: &hir::Expr, field: &str, env: &LEnv, st: &St) -> Expr {
        if let Some((r, renv)) = self.peel_call(record, env) {
            if let H::Record(fs) = &*r.kind {
                if let Some(i) = fs.iter().position(|(n, _)| &**n == field) {
                    let es: Vec<&hir::Expr> = fs.iter().map(|(_, e)| e).collect();
                    if self.others_infallible(&es, i, &renv) {
                        return self.expr(es[i], &renv, st);
                    }
                }
            }
        }
        if let Some(x) = self.try_const_table_field(record, field, env, st) {
            return x;
        }
        let r = self.expr(record, env, st);
        let sym = Sym::new(field);
        if self.is_ref(r.ty) {
            return self.ref_op(crate::ir::RefOp::Field(sym), vec![r]);
        }
        match self.shape_of(r.ty).cloned() {
            Some(Shape::Record(fields)) => {
                if let Some((loc, fs)) = self.field_slot(&fields, sym) {
                    let fsid = self.sid(&fs);
                    return Expr::new(Ty::Enc(fsid), ExprKind::Slice { base: r, loc });
                }
                return Expr::new(Ty::Val, ExprKind::Fail("Attempted to access a field that the record does not have.".into()));
            }
            // A record built as a function over an enumerated set of strings
            // (`[k \in {"a", "b"} |-> e]`): the slot of the key.
            Some(Shape::Fcn { dom, range, .. }) => {
                if let Some(i) = dom.iter().position(|k| matches!(k, Value::Str(s) if *s == sym)) {
                    let loc = SlotLayout::of_fixed(&range, dom.len()).loc(0, i);
                    let fsid = self.sid(&range);
                    return Expr::new(Ty::Enc(fsid), ExprKind::Slice { base: r, loc });
                }
            }
            Some(Shape::Union(arms)) => {
                if let Some(x) = self.union_field(r.clone(), &arms, sym) {
                    return x;
                }
            }
            // A record built with `:>` and `@@` (a map over strings): the
            // slot of the key (absent: a runtime error, which the
            // interpreter reports).
            Some(Shape::Map { key, range, .. }) => {
                if self.map_parts(r.ty).is_some() {
                    if let Ok(rank) = tlx_layout::layout::rank(&key, &Value::Str(sym)) {
                        return self.map_get(r, int_lit(rank as i64), &range);
                    }
                } else if self.sorted_map_info(r.ty).is_some() {
                    let ksid = self.sid(&key);
                    if let Some(k) = self.const_words(&Value::Str(sym), ksid) {
                        return self.sorted_map_get(r, k, &range);
                    }
                }
            }
            _ => {}
        }
        if let Some(v) = typed::const_of(&r).and_then(|v| tlx_value::ops::field(&v, sym).ok()) {
            return const_expr(v);
        }
        Expr::new(Ty::Val, ExprKind::ValField(to_val(r), sym))
    }

    /// Location and shape of field `f` of a record shape (interning the
    /// shapes of the fields before it).
    fn field_slot(&mut self, fields: &[(Sym, Shape)], f: Sym) -> Option<(FieldLoc, Shape)> {
        let fl = FieldLayout::of_shapes(fields.iter().map(|(_, fs)| fs));
        for ((name, fs), &loc) in fields.iter().zip(fl.locs.iter()) {
            if *name == f {
                return Some((loc, fs.clone()));
            }
            self.sid(fs);
        }
        None
    }

    /// `r.f` for a union of records: one location per arm, if the field has
    /// the same shape (or an integer shape) in every arm that has it.
    fn union_field(&mut self, r: Expr, arms: &[Shape], f: Sym) -> Option<Expr> {
        let mut found: Vec<Option<(FieldLoc, Shape)>> = Vec::new();
        for arm in arms {
            found.push(match arm {
                Shape::Record(fields) => self.field_slot(fields, f),
                _ => None,
            });
        }
        let shapes: Vec<&Shape> = found.iter().flatten().map(|(_, s)| s).collect();
        let first = (*shapes.first()?).clone();
        if shapes.iter().all(|s| **s == first) {
            let fsid = self.sid(&first);
            let locs: Vec<Option<FieldLoc>> = found.iter().map(|h| h.as_ref().map(|(o, _)| *o)).collect();
            return Some(Expr::new(Ty::Enc(fsid), ExprKind::UnionField { base: r, locs: locs.into() }));
        }
        if shapes.iter().all(|s| matches!(s, Shape::Int { .. })) {
            let entries: Vec<Option<(FieldLoc, i64)>> = found
                .iter()
                .map(|h| match h {
                    Some((o, Shape::Int { lo, .. })) => Some((*o, *lo)),
                    _ => None,
                })
                .collect();
            return Some(Expr::new(Ty::Int, ExprKind::UnionFieldInt { base: r, entries: entries.into() }));
        }
        self.union_field_joined(r, arms.len(), &found)
    }

    /// `r.f` for a union of records whose arms store the field with different
    /// shapes (e.g. per-arm atom universes, `Int` in one arm and
    /// `Union([Int, Atom])` in another, `Int` in some arms and `Atom` in
    /// others, or sets/records of differing arm shapes): coerce each arm's
    /// slot into the joined field shape and dispatch on the union tag.
    /// Keeps the field encoded so downstream comparisons, applications,
    /// `EXCEPT`s, and record literals stay native instead of cascading into
    /// boxed `ValField` / `ValOp` / `Interp` host regions.
    fn union_field_joined(&mut self, r: Expr, arms: usize, found: &[Option<(FieldLoc, Shape)>]) -> Option<Expr> {
        const MAX_ARMS: usize = 32;
        if arms > MAX_ARMS {
            return None;
        }
        let mut joined = Shape::Never;
        for (_, s) in found.iter().flatten() {
            joined = joined.join(s);
        }
        if matches!(joined, Shape::Dyn | Shape::Never | Shape::Ref(_))
            || has_dyn_or_ref(&joined)
            || tlx_layout::layout::words(&joined) > 4096
        {
            return None;
        }
        // Intern union arms before the union itself so `union_int` /
        // `union_int_eq` (which use read-only `Typing::lookup`) always find
        // every arm shape.
        if let Shape::Union(u_arms) = &joined {
            for a in u_arms.iter() {
                self.sid(a);
            }
        }
        let tsid = self.sid(&joined);
        let mark = self.frame.snapshot();
        let (base, bind) = self.share(r);
        let tag = self.int_word(base.clone(), 0, arms as i64 - 1);
        let mut x = Expr::new(Ty::Enc(tsid), ExprKind::Fail("arm of a record union without the field".into()));
        for (i, entry) in found.iter().enumerate().rev() {
            let Some((loc, shape)) = entry else { continue };
            let ssid = self.sid(shape);
            let slot = Expr::new(Ty::Enc(ssid), ExprKind::Slice { base: base.clone(), loc: loc.offset_words(1) });
            let value = if ssid == tsid {
                slot
            } else if let Some(wrapped) = self.union_arm_coerce(&slot, tsid) {
                wrapped
            } else {
                let c = self.coerce_enc(slot, tsid);
                if c.ty != Ty::Enc(tsid) || matches!(&*c.kind, ExprKind::Convert(y) if matches!(y.ty, Ty::Enc(_) | Ty::Val)) {
                    self.frame.restore(mark);
                    return None;
                }
                c
            };
            x = Expr::new(Ty::Enc(tsid), ExprKind::If(eq(tag.clone(), int_lit(i as i64)), value, x));
        }
        Some(let_in(bind, x))
    }

    /// Lower the receiver `func` of `func[args]` under `keep_lazy = true`.
    /// Returns `Ok(f)` on success, or `Err(fallback)` if lowering unwound:
    /// at the outermost non-`keep_lazy` boundary, restores the frame and falls
    /// back to `ExprKind::Interp` on the full `func[args]` expression (so
    /// `tlx-eval` evaluates `func` under `keep_lazy = true` and `args`/body
    /// under the caller's strictness without introducing new IR ops); inside
    /// an outer `keep_lazy` receiver, propagates the unwind upward.
    pub(super) fn lower_fn_receiver(&mut self, func: &hir::Expr, args: &[hir::Expr], env: &LEnv, st: &St) -> Result<Expr, Expr> {
        let was_unwinding = self.expr_unwind;
        let mark = (!self.keep_lazy && !was_unwinding).then(|| self.frame.snapshot());
        let f = self.with_keep_lazy(true, |this| this.expr(func, env, st));
        if !self.expr_unwind {
            return Ok(f);
        }
        if let Some(mark) = mark {
            self.frame.restore(mark);
            let app = hir::Expr::new(H::FnApp { func: func.clone(), args: args.to_vec() }, func.span);
            if let Some(x) = self.try_interp(&app, env) {
                self.expr_unwind = false;
                return Err(x);
            }
        }
        Err(f)
    }

    /// `f[arg]`.
    pub(super) fn typed_fn_app(&mut self, func: &hir::Expr, arg: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        if let Some(x) = self.inline_fn_def(func, std::slice::from_ref(arg), env, st) {
            return x;
        }
        if self.expr_unwind {
            return Expr::new(Ty::Val, ExprKind::Fail("expression lowering unwind".into()));
        }
        if let Some((c, cenv)) = self.literal_component(func, arg, env) {
            return self.expr(&c, &cenv, st);
        }
        if let Some(x) = self.try_const_table_subscript(func, arg, env, st) {
            return x;
        }
        let f = match self.lower_fn_receiver(func, std::slice::from_ref(arg), env, st) {
            Ok(f) => f,
            Err(fallback) => return fallback,
        };
        let f = self.encode_const_fn(f);
        if self.is_ref(f.ty) {
            let k = self.ref_expr(arg, env, st);
            return self.ref_op(crate::ir::RefOp::Apply, vec![f, k]);
        }
        if let Some((key, range)) = self.map_parts(f.ty) {
            if let Some(r) = self.map_key_rank_hir(&key, arg, env, st, true) {
                return self.map_get(f, r, &range);
            }
        }
        if let Some((key, range, _, _, _)) = self.sorted_map_info(f.ty) {
            let k = self.sorted_map_key_hir(&key, arg, env, st);
            return self.sorted_map_get(f, k, &range);
        }
        // A tuple key on a product domain: f[<<a, b>>].
        if let (Some(Shape::Fcn { dom, .. }), Some((t, tenv))) = (self.shape_of(f.ty).cloned(), self.peel(arg, env)) {
            if let H::Tuple(es) = &*t.kind {
                if es.len() >= 2 && matches!(dom.first(), Some(Value::Tuple(_))) {
                    let comps: Vec<Expr> = es.iter().map(|e| self.expr(e, &tenv, st)).collect();
                    if let Some(x) = self.apply_product(f.clone(), comps) {
                        return x;
                    }
                }
            }
        }
        let a = self.expr(arg, env, st);
        if let Some(x) = self.apply_union(&f, &a) {
            return x;
        }
        if let (Some(Shape::Fcn { dom, .. }), Some(Shape::Tuple(parts))) = (self.shape_of(f.ty).cloned(), self.shape_of(a.ty).cloned()) {
            if matches!(dom.first(), Some(Value::Tuple(_))) && !matches!(&*a.kind, ExprKind::Const(_)) {
                let (a, bind) = self.share(a);
                let fl = FieldLayout::of_shapes(parts.iter());
                let mut comps = Vec::with_capacity(parts.len());
                for (p, &loc) in parts.iter().zip(fl.locs.iter()) {
                    let psid = self.sid(p);
                    comps.push(Expr::new(Ty::Enc(psid), ExprKind::Slice { base: a.clone(), loc }));
                }
                if let Some(x) = self.apply_product(f.clone(), comps) {
                    return let_in(bind, x);
                }
                return self.apply_enc(f, a);
            }
        }
        self.apply_enc(f, a)
    }

    /// A constant function applied to a computed argument: encoded.
    pub(super) fn encode_const_fn(&mut self, f: Expr) -> Expr {
        match &*f.kind {
            ExprKind::Const(v @ (Value::Fcn(..) | Value::Tuple(_) | Value::Record(_))) if f.ty == Ty::Val => {
                let enc = self.fit_shape(std::slice::from_ref(v)).and_then(|s| {
                    let sid = self.sid(&s);
                    self.const_words(v, sid)
                });
                enc.unwrap_or(f)
            }
            _ => f,
        }
    }

    /// `f[a]` on an encoded function-like value (boxed if not typeable).
    fn apply_enc(&mut self, f: Expr, a: Expr) -> Expr {
        // A union argument of a function over atoms: its atom arm.
        let a = match self.shape_of(f.ty) {
            Some(Shape::Fcn { dom, .. }) if !matches!(dom.first(), Some(Value::Int(_) | Value::Tuple(_))) => {
                self.narrow_union(a, |s| matches!(s, Shape::Atom(_)))
            }
            Some(Shape::Record(_)) => self.narrow_union(a, |s| matches!(s, Shape::Atom(_))),
            _ => a,
        };
        if let Some((key, range)) = self.map_parts(f.ty) {
            if let Some(r) = self.map_key_rank(&key, a.clone(), true) {
                return self.map_get(f, r, &range);
            }
        }
        if let Some((key, range, _, _, _)) = self.sorted_map_info(f.ty) {
            let ksid = self.sid(&key);
            let k = if let ExprKind::Const(v) = &*a.kind {
                match self.const_words_semantic(v, ksid) {
                    Some(cw) => cw,
                    None => return Expr::new(Ty::Val, ExprKind::Apply(to_val(f), to_val(a))),
                }
            } else {
                self.sorted_map_coerce_key(&key, a)
            };
            return self.sorted_map_get(f, k, &range);
        }
        if let Some(Shape::Seq { elem, .. }) = self.shape_of(f.ty).cloned() {
            if let Ok(ai) = self.as_int(a.clone()) {
                return self.seq_index(f, ai, &elem);
            }
        }
        // A function of a fixed domain applied to a constant outside it (or
        // incompatible with its domain): a runtime error. Lazy/non-inert keys
        // defer to runtime so setup never forces non-enumerable values.
        if let (Some(shape), ExprKind::Const(k)) = (self.shape_of(f.ty).cloned(), &*a.kind) {
            if matches!(
                lookup_const_key(&shape, k),
                Some(ConstKeyLookup::Absent | ConstKeyLookup::TypeError | ConstKeyLookup::DynamicAbsent { .. })
            ) {
                return Expr::new(Ty::Val, ExprKind::Fail("Attempted to apply a function to an argument not in its domain.".into()));
            }
        }
        match self.select(&f, &a) {
            Some((sel, elem_sid)) => self.apply_sel(f, a, sel, elem_sid),
            None => match (typed::const_of(&f), typed::const_of(&a)) {
                (Some(fv), Some(av))
                    if tlx_value::order::self_comparison_is_inert(&fv) && tlx_value::order::self_comparison_is_inert(&av) =>
                {
                    match tlx_value::ops::apply(&fv, &av) {
                        Ok(v) => const_expr(v),
                        Err(_) => Expr::new(Ty::Val, ExprKind::Apply(to_val(f), to_val(a))),
                    }
                }
                _ => Expr::new(Ty::Val, ExprKind::Apply(to_val(f), to_val(a))),
            },
        }
    }

    /// `f[a]` where `f` is a union with function-like arms (e.g. a tuple or
    /// `NIL`, or tuples of different lengths): apply on the arm of the
    /// value; any other arm, or an arm where `a` is statically outside the
    /// domain, is a runtime error (as in TLC), which the interpreter then
    /// reports. Several arms must give results of one representation
    /// (integers are unboxed).
    fn apply_union(&mut self, f: &Expr, a: &Expr) -> Option<Expr> {
        let Some(Shape::Union(arms)) = self.shape_of(f.ty).cloned() else { return None };
        let applicable: Vec<usize> = (0..arms.len())
            .filter(|&i| matches!(arms[i], Shape::Tuple(_) | Shape::Seq { .. } | Shape::Fcn { .. } | Shape::Map { .. } | Shape::Record(_)))
            .collect();
        if applicable.is_empty() {
            return None;
        }
        let (fb, bind) = self.share(f.clone());
        let (a, abind) = if applicable.len() > 1 { self.share(a.clone()) } else { (a.clone(), None) };
        let mut results: Vec<(usize, Expr)> = Vec::new();
        for &i in &applicable {
            let asid = self.sid(&arms[i]);
            let payload = Expr::new(Ty::Enc(asid), ExprKind::Slice { base: fb.clone(), loc: FieldLoc::Words(1) });
            let r = self.apply_enc(payload, a.clone());
            match &*r.kind {
                ExprKind::Fail(_) => continue,
                _ if r.ty == Ty::Val => return None,
                _ => results.push((i, r)),
            }
        }
        if results.is_empty() {
            return None;
        }
        if results.windows(2).any(|w| w[0].1.ty != w[1].1.ty) {
            // Integers of different ranges: unboxed.
            let ints: Option<Vec<(usize, Expr)>> = results.iter().map(|(i, r)| self.as_int(r.clone()).ok().map(|x| (*i, x))).collect();
            results = ints?;
        }
        let ty = results[0].1.ty;
        let tag = self.int_word(fb, 0, arms.len() as i64 - 1);
        let mut x = Expr::new(ty, ExprKind::Fail("Attempted to apply a non-function value.".into()));
        for (i, r) in results.into_iter().rev() {
            x = Expr::new(ty, ExprKind::If(eq(tag.clone(), int_lit(i as i64)), r, x));
        }
        Some(let_in(bind.into_iter().chain(abind), x))
    }

    /// `<<e1, ..., en>>[k]` / `[f |-> e, ...]["f"]` for a literal (possibly
    /// behind a definition or a by-name argument) and a constant key: the
    /// component expression.
    fn literal_component(&self, func: &hir::Expr, arg: &hir::Expr, env: &LEnv) -> Option<(hir::Expr, LEnv)> {
        let (f, fenv) = self.peel_call(func, env)?;
        let key = self.const_value(arg, env)?;
        let (i, es): (usize, Vec<&hir::Expr>) = match (&*f.kind, key) {
            (H::Tuple(es), Value::Int(k)) if k >= 1 && (k as usize) <= es.len() => (k as usize - 1, es.iter().collect()),
            (H::Record(fs), Value::Str(s)) => (fs.iter().position(|(n, _)| Sym::new(n) == s)?, fs.iter().map(|(_, e)| e).collect()),
            _ => return None,
        };
        self.others_infallible(&es, i, &fenv).then(|| (es[i].clone(), fenv))
    }

    /// Whether the components of a tuple or record literal other than the
    /// `i`-th cannot fail: only then may a projection skip them (TLC
    /// evaluates the whole literal, so an error in any component is
    /// reported).
    pub(super) fn others_infallible(&self, es: &[&hir::Expr], i: usize, env: &LEnv) -> bool {
        es.iter().enumerate().all(|(j, e)| j == i || self.infallible(e, env))
    }

    /// A conservative check that evaluating `e` cannot fail: constants,
    /// variables, bound values, and tuples/records/sets of them.
    fn infallible(&self, e: &hir::Expr, env: &LEnv) -> bool {
        match &*e.kind {
            H::Num(_) | H::Str(_) | H::Bool(_) | H::Var(_) => true,
            H::Local(l) => matches!(env.lookup(*l, &self.ip.prog), Some(LBind::Ir(_))),
            H::Tuple(es) | H::SetEnum(es) => es.iter().all(|x| self.infallible(x, env)),
            H::Record(fs) => fs.iter().all(|(_, x)| self.infallible(x, env)),
            _ => self.const_value(e, env).is_some(),
        }
    }

    /// How argument `a` selects a slot of encoded function/tuple/record `f`
    /// (and the slot's shape).
    pub(super) fn select(&mut self, f: &Expr, a: &Expr) -> Option<(Sel, ShapeId)> {
        let shape = self.shape_of(f.ty)?.clone();
        let konst = match &*a.kind {
            ExprKind::Const(v) => Some(v),
            _ => None,
        };
        match shape {
            Shape::Record(fields) => {
                if let Some(Value::Str(sym)) = konst {
                    let (loc, fs) = self.field_slot(&fields, *sym)?;
                    return Some((Sel::Loc(loc), self.sid(&fs)));
                }
                // A computed string key of a record with fields of one shape
                // (e.g. a function over a set of strings).
                let Some(Shape::Atom(univ)) = self.shape_of(a.ty).cloned() else { return None };
                let first = fields.first()?.1.clone();
                if fields.iter().any(|(_, f)| *f != first) {
                    return None;
                }
                let table: Vec<i32> =
                    univ.iter().map(|u| fields.iter().position(|(n, _)| *u == Value::Str(*n)).map_or(-1, |p| p as i32)).collect();
                let slot = SlotLayout::of_fixed(&first, fields.len());
                Some((Sel::Index(IndexMap::Table(table.into()), slot), self.sid(&first)))
            }
            Shape::Tuple(elems) => {
                if let Some(Value::Int(k)) = konst {
                    if *k < 1 || *k as usize > elems.len() {
                        return None;
                    }
                    let k = *k as usize;
                    let fl = FieldLayout::of_shapes(elems.iter());
                    for es in &elems[..k - 1] {
                        self.sid(es);
                    }
                    return Some((Sel::Loc(fl.locs[k - 1]), self.sid(&elems[k - 1])));
                }
                // Dynamic index: only for homogeneous tuples.
                let first = elems.first()?.clone();
                if elems.iter().any(|e| *e != first) || !self.int_like(a) {
                    return None;
                }
                let slot = SlotLayout::of_fixed(&first, elems.len());
                Some((Sel::Index(IndexMap::IntRange { lo: 1, n: elems.len() as u32 }, slot), self.sid(&first)))
            }
            Shape::Fcn { dom, range, witness, .. } => {
                let slot = SlotLayout::of_fixed(&range, dom.len());
                let rsid = self.sid(&range);
                if let Some(k) = konst {
                    let ConstKeyLookup::InDomain(pos) = lookup_fcn_const_key(&dom, witness, k) else {
                        return None;
                    };
                    return Some((Sel::Loc(slot.loc(0, pos)), rsid));
                }
                // Contiguous integer domain.
                if self.int_like(a) {
                    if let Some(Value::Int(lo)) = dom.first() {
                        let contiguous = dom.iter().enumerate().all(|(i, d)| *d == Value::Int(lo + i as i64));
                        if contiguous {
                            return Some((Sel::Index(IndexMap::IntRange { lo: *lo, n: dom.len() as u32 }, slot), rsid));
                        }
                    }
                    return None;
                }
                // Atom argument: table from its universe to domain positions.
                if let Some(Shape::Atom(univ)) = self.shape_of(a.ty) {
                    let table: Vec<i32> = univ
                        .iter()
                        .map(|u| match lookup_fcn_const_key(&dom, witness, u) {
                            ConstKeyLookup::InDomain(p) => p as i32,
                            _ => -1,
                        })
                        .collect();
                    return Some((Sel::Index(IndexMap::Table(table.into()), slot), rsid));
                }
                // A flat product argument (e.g. a tuple of atoms) of a
                // function over some such tuples: the position from a
                // constant table indexed by the argument's rank.
                let ashape = self.shape_of(a.ty)?.clone();
                let radices = flat_radices(&ashape)?;
                let u: u64 = radices.iter().product();
                if u == 0 || u > 4096 {
                    return None;
                }
                let n = dom.len() as i64;
                // Positions encoded in full-width Int{-1..i64::MAX} (word = position + 1).
                let mut table = vec![0u64; u as usize];
                for (i, d) in dom.iter().enumerate() {
                    if let Ok(r) = tlx_layout::layout::rank_semantic(&ashape, d) {
                        table[r as usize] = i as u64 + 1;
                    }
                }
                let elem_shape = Shape::Int { lo: -1, hi: i64::MAX };
                let psid = self.sid(&elem_shape);
                let tsid = self.sid(&Shape::Tuple(vec![elem_shape; u as usize].into()));
                let rank = Expr::new(Ty::Int, ExprKind::RankFlat { x: a.clone(), radices: radices.into() });
                let base = Expr::new(Ty::Enc(tsid), ExprKind::ConstWords(table.into()));
                let idx_slot = Expr::new(
                    Ty::Enc(psid),
                    ExprKind::Index { base, arg: rank, map: IndexMap::IntRange { lo: 0, n: u as u32 }, slot: SlotLayout::Words(1) },
                );
                let pos = Expr::new(Ty::Int, ExprKind::Convert(idx_slot));
                Some((Sel::Pos(pos, n as u32, slot), rsid))
            }
            _ => None,
        }
    }

    /// The slot of `f` that `a` selects (see `select`).
    pub(super) fn apply_sel(&self, f: Expr, a: Expr, sel: Sel, elem_sid: ShapeId) -> Expr {
        let k = match sel {
            Sel::Loc(loc) => ExprKind::Slice { base: f, loc },
            Sel::Index(map, slot) => {
                let arg = self.index_arg(&map, a);
                ExprKind::Index { base: f, arg, map, slot }
            }
            Sel::Pos(pos, n, slot) => ExprKind::Index { base: f, arg: pos, map: IndexMap::IntRange { lo: 0, n }, slot },
        };
        Expr::new(Ty::Enc(elem_sid), k)
    }

    /// The argument of an indexed slot access (unboxed for integer ranges).
    fn index_arg(&self, map: &IndexMap, a: Expr) -> Expr {
        match map {
            IndexMap::IntRange { .. } => either(self.as_int(a)),
            IndexMap::Table(_) => a,
        }
    }

    /// `[b EXCEPT ![k1]... = v1, ...]` on an encoded `b`: updates apply in
    /// order; a path `![a][b]` updates `@[a]` with `[@[a] EXCEPT ![b] = ...]`.
    pub(super) fn typed_except(
        &mut self,
        base: &hir::Expr,
        updates: &[(Vec<hir::ExceptKey>, hir::Expr)],
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let mut cur = self.expr(base, env, st);
        if self.is_ref(cur.ty) {
            let Ty::Enc(rsid) = cur.ty else { unreachable!() };
            if !updates.iter().all(|(_, val)| self.preserves_lazy_into(val, env, self.typing.shape(rsid), st)) {
                return None;
            }
            return Some(self.ref_except(cur, updates, env, st));
        }
        if !matches!(cur.ty, Ty::Enc(_)) {
            return None;
        }
        for (keys, val) in updates {
            cur = self.except_path(cur, keys, val, env, st)?;
        }
        Some(cur)
    }

    /// `f[<<k1, ..., kn>>]` on a function whose domain is a product of
    /// integer ranges / atom sets: the slot at the mixed-radix position
    /// (a key outside the domain is a runtime error, as in TLC).
    pub(super) fn apply_product(&mut self, f: Expr, comps: Vec<Expr>) -> Option<Expr> {
        let Some(Shape::Fcn { dom, range, .. }) = self.shape_of(f.ty).cloned() else { return None };
        let (pos, valid, binds) = self.product_key(&dom, comps)?;
        let rsid = self.sid(&range);
        let slot_layout = SlotLayout::of_fixed(&range, dom.len());
        let map = IndexMap::IntRange { lo: 0, n: dom.len() as u32 };
        let slot = Expr::new(Ty::Enc(rsid), ExprKind::Index { base: f, arg: pos, map, slot: slot_layout });
        let fail = Expr::new(Ty::Enc(rsid), ExprKind::Fail("Attempted to apply a function to an argument not in its domain.".into()));
        Some(let_in(binds, Expr::new(Ty::Enc(rsid), ExprKind::If(valid, slot, fail))))
    }

    /// Position of the tuple key `comps` in `dom` (sorted tuples forming a
    /// full product of per-component columns), whether it is in the domain,
    /// and the temps to bind first.
    fn product_key(&mut self, dom: &[Value], comps: Vec<Expr>) -> Option<(Expr, Expr, Vec<(Temp, Expr)>)> {
        let n = comps.len();
        if n < 2 || dom.is_empty() || dom.len() > 1 << 16 {
            return None;
        }
        let mut cols: Vec<Vec<Value>> = vec![Vec::new(); n];
        for d in dom {
            let Value::Tuple(es) = d else { return None };
            if es.len() != n {
                return None;
            }
            for (c, e) in cols.iter_mut().zip(es.iter()) {
                c.push(e.clone());
            }
        }
        for c in cols.iter_mut() {
            c.sort();
            c.dedup();
        }
        // The domain must be exactly the product, in lexicographic order.
        if cols.iter().map(|c| c.len()).product::<usize>() != dom.len() {
            return None;
        }
        let mut binds = Vec::new();
        let mut pos: Option<Expr> = None;
        let mut valid = Vec::new();
        for (col, comp) in cols.iter().zip(comps) {
            let (p, ok) = self.column_position(col, comp)?;
            let (p, b) = self.share(p);
            binds.extend(b);
            if let Some(ok) = ok {
                valid.push(ok(p.clone()));
            }
            let size = int_lit(col.len() as i64);
            pos = Some(match pos {
                None => p,
                Some(acc) => {
                    let scaled = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Mul, acc, size));
                    Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, scaled, p))
                }
            });
        }
        Some((pos?, and_all(valid), binds))
    }

    /// Position of `x` within a sorted column of domain values, and a check
    /// (on the position) that `x` is in the column.
    fn column_position(&mut self, col: &[Value], x: Expr) -> Option<(Expr, Option<Box<dyn Fn(Expr) -> Expr>>)> {
        if let ExprKind::Const(v) = &*x.kind {
            if !tlx_value::order::self_comparison_is_inert(v) {
                return None;
            }
            let mut p = -1i64;
            for (i, c) in col.iter().enumerate() {
                if tlx_value::order::eq_tlc(c, v).ok()? && p < 0 {
                    p = i as i64;
                }
            }
            let ok: Box<dyn Fn(Expr) -> Expr> = Box::new(|p| Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, p, int_lit(0))));
            return Some((int_lit(p), Some(ok)));
        }
        if let Some(Value::Int(lo)) = col.first() {
            let lo = *lo;
            let contiguous = col.iter().enumerate().all(|(i, c)| *c == Value::Int(lo + i as i64));
            if !contiguous {
                return None;
            }
            let xi = self.as_int(x).ok()?;
            let p = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, xi, int_lit(lo)));
            let hi = col.len() as i64 - 1;
            let ok: Box<dyn Fn(Expr) -> Expr> = Box::new(move |p: Expr| {
                and(vec![
                    Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, p.clone(), int_lit(0))),
                    Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, p, int_lit(hi))),
                ])
            });
            return Some((p, Some(ok)));
        }
        let Some(Shape::Atom(univ)) = self.shape_of(x.ty).cloned() else { return None };
        let mut table = Vec::with_capacity(univ.len());
        for u in univ.iter() {
            let mut pos = -1i32;
            for (i, c) in col.iter().enumerate() {
                if tlx_value::order::eq_tlc(c, u).ok()? && pos < 0 {
                    pos = i as i32;
                }
            }
            table.push(pos);
        }
        let p = Expr::new(Ty::Int, ExprKind::Lookup { x, table: table.into() });
        let ok: Box<dyn Fn(Expr) -> Expr> = Box::new(|p| Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, p, int_lit(0))));
        Some((p, Some(ok)))
    }

    /// `[b EXCEPT !k1!k2... = val]` on an encoded `b` (the result has `b`'s
    /// encoding). `@` in `val` is the old value at the full path.
    pub(super) fn except_path(&mut self, b: Expr, keys: &[hir::ExceptKey], val: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let Ty::Enc(bsid) = b.ty else { return None };
        if keys.is_empty() {
            // `@` is the old value of the selected slot. Bind `self.at` before
            // checking `preserves_lazy_into` so `@` (e.g. `@ \o append_records`)
            // sees the slot's encoding.
            let saved = self.at.replace(b);
            let ok = self.preserves_lazy_into(val, env, self.typing.shape(bsid), st);
            let out = if ok {
                let v = self.expr_into(val, env, st, bsid);
                Some(self.coerce_enc(v, bsid))
            } else {
                None
            };
            self.at = saved;
            return out;
        }
        // Bind the base (and a computed key) once: both are used twice.
        let (b, bind_b) = self.share(b);
        let key = match &keys[0] {
            hir::ExceptKey::Field(f) => val_lit(Value::str(f)),
            hir::ExceptKey::Index(ix) if ix.len() == 1 => {
                // A tuple key on a product domain: ![<<a, b>>] (as `![a, b]`).
                if let (Some(Shape::Fcn { dom, .. }), Some((t, tenv))) = (self.shape_of(b.ty).cloned(), self.peel(&ix[0], env)) {
                    if let H::Tuple(es) = &*t.kind {
                        if es.len() >= 2 && matches!(dom.first(), Some(Value::Tuple(_))) {
                            let comps: Vec<Expr> = es.iter().map(|e| self.expr(e, &tenv, st)).collect();
                            if let Some(x) = self.except_product(b.clone(), bind_b.clone(), comps, keys, val, env, st) {
                                return Some(x);
                            }
                        }
                    }
                }
                if let Some((key, _, _, _, _)) = self.sorted_map_info(b.ty) {
                    if self.constructs(&ix[0], env) {
                        let ksid = self.sid(&key);
                        self.expr_into(&ix[0], env, st, ksid)
                    } else {
                        self.expr(&ix[0], env, st)
                    }
                } else {
                    self.expr(&ix[0], env, st)
                }
            }
            hir::ExceptKey::Index(ix) => {
                // ![a, b] on a product domain.
                let comps: Vec<Expr> = ix.iter().map(|a| self.expr(a, env, st)).collect();
                return self.except_product(b, bind_b, comps, keys, val, env, st);
            }
        };
        if self.map_parts(b.ty).is_some() {
            let x = self.map_except(b, key, keys, val, env, st)?;
            return Some(let_in(bind_b, x));
        }
        if self.sorted_map_info(b.ty).is_some() {
            let x = self.sorted_map_except(b, key, keys, val, env, st)?;
            return Some(let_in(bind_b, x));
        }
        if let Some(Shape::Seq { elem, max_len }) = self.shape_of(b.ty).cloned() {
            let x = self.seq_except(b, key, &elem, max_len, keys, val, env, st)?;
            return Some(let_in(bind_b, x));
        }
        if let (ExprKind::Const(k), Some(shape)) = (&*key.kind, self.shape_of(b.ty).cloned()) {
            // Tuples, records, and fixed-domain functions as the interpreter
            // treats them: a key rejected by the witness is an error; a
            // comparable key outside the domain leaves the value unchanged;
            // non-inert/lazy keys defer to boxed runtime EXCEPT.
            let fail = || Expr::new(Ty::Enc(bsid), ExprKind::Fail("EXCEPT with a key of the wrong kind".into()));
            match lookup_const_key(&shape, k) {
                Some(ConstKeyLookup::InDomain(_)) | None => {}
                Some(ConstKeyLookup::Absent) => return Some(let_in(bind_b, b)),
                Some(ConstKeyLookup::TypeError) => return Some(fail()),
                Some(ConstKeyLookup::DynamicAbsent { enum_ok: true }) => {
                    let Shape::Fcn { dom, range, .. } = &shape else { unreachable!("DynamicAbsent is only for Shape::Fcn") };
                    let w_off = SlotLayout::of_fixed(range, dom.len()).array_words(dom.len());
                    let w_word = self.int_word(b.clone(), w_off, 1);
                    return Some(let_in(bind_b, Expr::new(Ty::Enc(bsid), ExprKind::If(eq(w_word, int_lit(1)), b, fail()))));
                }
                Some(ConstKeyLookup::DynamicAbsent { enum_ok: false }) | Some(ConstKeyLookup::Defer) => return None,
            }
        }
        // A union of function-like arms (e.g. a snapshot that is a function or
        // a placeholder value): the arm's tag selects the one to update.
        if let Some(Shape::Union(_)) = self.shape_of(b.ty) {
            let x = self.except_union(b, key, keys, val, env, st)?;
            return Some(let_in(bind_b, x));
        }
        let x = self.except_at(b, key, keys, val, env, st)?;
        Some(let_in(bind_b, x))
    }

    /// `[b EXCEPT ![k1]... = val]` on an encoded `b` with its first key
    /// `key` already lowered (the caller shares `b`). `@` in `val` is the
    /// old value at the slot `key` selects.
    fn except_at(&mut self, b: Expr, key: Expr, keys: &[hir::ExceptKey], val: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let Ty::Enc(bsid) = b.ty else { return None };
        let (key, bind_k) = self.share(key);
        // A union key (e.g. `Int | Atom`) on an enumerated `Fcn` can be
        // dispatched by arm tag when every arm is `eq_tlc`-comparable with
        // every domain key (non-matching arms map to `-1`, leaving `b`
        // unchanged). Dynamic witnesses still fall back because a runtime
        // interval witness rejects non-integer keys; interval witnesses use
        // `select` -> `as_int` (`union_int`), which rejects non-integers.
        let (sel, elem_sid, bind_p) = match (self.shape_of(key.ty), self.shape_of(b.ty)) {
            (Some(Shape::Union(_)), Some(Shape::Fcn { witness: tlx_layout::FcnWitness::Enumerated, .. })) => {
                self.union_fcn_except_sel(&b, &key)?
            }
            (Some(Shape::Union(_)), Some(Shape::Fcn { witness: tlx_layout::FcnWitness::Dynamic, .. })) => return None,
            _ => {
                let (sel, elem_sid) = self.select(&b, &key)?;
                (sel, elem_sid, None)
            }
        };
        // `ExceptIndex` with `IndexMap::Table` leaves `b` unchanged on `-1`:
        // only valid when every absent atom in `key`'s universe is admitted by
        // `b`'s witness without raising a TLC type/comparison error.
        if let Sel::Index(IndexMap::Table(ref table), _) = sel {
            if table.contains(&-1) {
                let Some(Shape::Atom(univ)) = self.shape_of(key.ty) else { return None };
                match self.shape_of(b.ty)? {
                    Shape::Record(_) => {
                        if !univ.iter().all(|u| matches!(u, Value::Str(_))) {
                            return None;
                        }
                    }
                    Shape::Fcn { dom, witness: tlx_layout::FcnWitness::Enumerated, .. } => {
                        if !univ.iter().all(|u| dom.iter().all(|d| tlx_value::order::eq_tlc(d, u).is_ok())) {
                            return None;
                        }
                    }
                    _ => return None,
                }
            }
        }
        let old = self.apply_sel(b.clone(), key.clone(), sel.clone(), elem_sid);
        let v = self.except_path(old, &keys[1..], val, env, st)?;
        let k = match sel {
            Sel::Loc(loc) => ExprKind::ExceptAt { base: b, loc, value: v },
            Sel::Index(map, slot) => {
                let arg = self.index_arg(&map, key);
                ExprKind::ExceptIndex { base: b, arg, map, slot, value: v }
            }
            Sel::Pos(pos, n, slot) => ExprKind::ExceptIndex { base: b, arg: pos, map: IndexMap::IntRange { lo: 0, n }, slot, value: v },
        };
        Some(let_in(bind_p.into_iter().chain(bind_k), Expr::new(Ty::Enc(bsid), k)))
    }

    /// Resolve a `Shape::Union` key on an `Enumerated` `Shape::Fcn` into a
    /// `Sel::Pos` position (`0..dom.len()` when in domain, `-1` when absent).
    /// Returns `None` if any arm can hold a value incomparable with `dom`,
    /// preserving TLC's comparison/type error.
    fn union_fcn_except_sel(&mut self, b: &Expr, key: &Expr) -> Option<(Sel, ShapeId, Option<(Temp, Expr)>)> {
        let Some(Shape::Union(arms)) = self.shape_of(key.ty).cloned() else { return None };
        let Some(Shape::Fcn { dom, range, witness: tlx_layout::FcnWitness::Enumerated, .. }) = self.shape_of(b.ty).cloned() else {
            return None;
        };
        if arms.iter().any(|a| matches!(a, Shape::Union(_))) {
            return None;
        }
        if !arms.iter().all(|arm| dom.iter().all(|d| typed::comparable(arm, d))) {
            return None;
        }
        let slot = SlotLayout::of_fixed(&range, dom.len());
        let rsid = self.sid(&range);
        let mut arm_positions: Vec<(usize, Expr)> = Vec::new();
        for (i, arm) in arms.iter().enumerate() {
            if dom.iter().all(|d| !arm.contains_semantic(d)) {
                continue;
            }
            let asid = self.sid(arm);
            let payload = Expr::new(Ty::Enc(asid), ExprKind::Slice { base: key.clone(), loc: FieldLoc::Words(1) });
            let arm_pos = match self.select(b, &payload)?.0 {
                Sel::Index(IndexMap::Table(table), _) => Expr::new(Ty::Int, ExprKind::Lookup { x: payload, table }),
                Sel::Index(IndexMap::IntRange { lo, n }, _) => {
                    let xi = self.as_int(payload).ok()?;
                    let (xi, bi) = self.share(xi);
                    let in_dom = and(vec![
                        Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, xi.clone(), int_lit(lo))),
                        Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Lt, xi.clone(), int_lit(lo.checked_add(i64::from(n))?))),
                    ]);
                    let off = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, xi, int_lit(lo)));
                    let_in(bi, Expr::new(Ty::Int, ExprKind::If(in_dom, off, int_lit(-1))))
                }
                Sel::Pos(p, _, _) => p,
                Sel::Loc(_) => return None,
            };
            arm_positions.push((i, arm_pos));
        }
        let mut pos = int_lit(-1);
        if !arm_positions.is_empty() {
            let tag = self.int_word(key.clone(), 0, arms.len() as i64 - 1);
            for (i, arm_pos) in arm_positions.into_iter().rev() {
                pos = Expr::new(Ty::Int, ExprKind::If(eq(tag.clone(), int_lit(i as i64)), arm_pos, pos));
            }
        }
        let (pos, bind_p) = self.share(pos);
        Some((Sel::Pos(pos, dom.len() as u32, slot), rsid, bind_p))
    }

    /// `[b EXCEPT ![k1]... = val]` on an encoded union `b` with function-like
    /// arms (e.g. a per-transaction snapshot that is a function, or a
    /// placeholder value before the transaction starts): the arm's tag
    /// selects the arm the update applies to, and the union is rebuilt with
    /// the same tag. `key` is evaluated once for every arm, as the
    /// interpreter evaluates the keys of an update before it looks at the
    /// value; the replacement is evaluated only in the arm the value has,
    /// so an update the value does not take leaves it unevaluated, as
    /// `except::update` does. An arm that is not function-like is the
    /// interpreter's non-function error (its `ops::select` refuses it); the
    /// fallback re-runs and reports it.
    fn except_union(&mut self, b: Expr, key: Expr, keys: &[hir::ExceptKey], val: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let Ty::Enc(bsid) = b.ty else { return None };
        let Some(Shape::Union(arms)) = self.shape_of(b.ty).cloned() else { return None };
        // (A nested union arm is left to the interpreter rather than guessed
        // at; `union_arms` does not produce one today.)
        if arms.iter().any(|a| matches!(a, Shape::Union(_))) {
            return None;
        }
        let applicable: Vec<usize> = (0..arms.len())
            .filter(|&i| matches!(arms[i], Shape::Record(_) | Shape::Tuple(_) | Shape::Seq { .. } | Shape::Fcn { .. } | Shape::Map { .. }))
            .collect();
        if applicable.is_empty() {
            return None;
        }
        let (key, bind_k) = self.share(key);
        let mut parts: Vec<(usize, Expr)> = Vec::with_capacity(applicable.len());
        for &i in &applicable {
            let asid = self.sid(&arms[i]);
            let payload = Expr::new(Ty::Enc(asid), ExprKind::Slice { base: b.clone(), loc: FieldLoc::Words(1) });
            let r = self.except_at(payload, key.clone(), keys, val, env, st)?;
            // Arm index, then the arm's encoding padded to the widest arm.
            parts.push((i, self.union_arm_coerce(&r, bsid)?));
        }
        let tag = self.int_word(b, 0, arms.len() as i64 - 1);
        let mut x = Expr::new(Ty::Enc(bsid), ExprKind::Fail("EXCEPT applied to a value that is not a function".into()));
        for (i, r) in parts.into_iter().rev() {
            x = Expr::new(Ty::Enc(bsid), ExprKind::If(eq(tag.clone(), int_lit(i as i64)), r, x));
        }
        Some(let_in(bind_k, x))
    }

    /// `(k :> v) @@ g` built into the fixed-domain function shape `sid`
    /// when `k` is statically in the domain: `g` with the slot of `k` set
    /// to `v` (the domain stays that of `g`). None otherwise.
    pub(super) fn fcn_merge_into(&mut self, f: &hir::Expr, g: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        let Some(Shape::Fcn { dom, range, witness, key_variants }) = self.shape_of(Ty::Enc(sid)).cloned() else { return None };
        // `(k :> v) @@ g` always builds an enumerated-domain function in TLC,
        // and replaces the domain key at `k` with `k`'s own construction witness.
        if witness == tlx_layout::FcnWitness::Interval || !key_variants.is_empty() {
            return None;
        }
        let (p, penv) = self.peel(f, env)?;
        let H::Builtin { op: B::ColonGt, args } = &*p.kind else { return None };
        if self.ip.is_builtin_overridden(B::ColonGt) {
            return None;
        }
        let key = self.expr(&args[0], &penv, st);
        if !is_trivial(&key) {
            return None;
        }
        // Only keep `g`'s fixed domain representation when `key` cannot carry a
        // different construction witness from `dom`.
        let key_exact = match &*key.kind {
            ExprKind::Const(kv) => dom.iter().any(|d| d.exact_eq(kv)),
            _ => dom.iter().all(|d| matches!(d, Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::ModelValue(_))),
        };
        if !key_exact {
            return None;
        }
        let base = self.expr_into(g, env, st, sid);
        if base.ty != Ty::Enc(sid) {
            return None;
        }
        let (b, bind_b) = self.share(base);
        let (sel, elem_sid) = self.select(&b, &key)?;
        // (`select` gives a fixed location only for a constant key in the
        // domain; a computed key must be in it whatever its value.)
        if matches!(sel, Sel::Index(..) | Sel::Pos(..)) && !self.cannot_fail(&self.apply_sel(b.clone(), key.clone(), sel.clone(), elem_sid))
        {
            return None;
        }
        let v = self.expr_into(&args[1], &penv, st, elem_sid);
        let v = self.coerce_enc(v, elem_sid);
        let k = match sel {
            Sel::Loc(loc) => ExprKind::ExceptAt { base: b, loc, value: v },
            Sel::Index(map, slot) => {
                let arg = self.index_arg(&map, key);
                ExprKind::ExceptIndex { base: b, arg, map, slot, value: v }
            }
            Sel::Pos(..) => return None,
        };
        let mut out = Expr::new(Ty::Enc(sid), k);
        if witness == tlx_layout::FcnWitness::Dynamic {
            let wsid = self.sid(&Shape::Int { lo: 0, hi: 1 });
            let one = Expr::new(Ty::Enc(wsid), ExprKind::ConstWords(vec![1u64].into()));
            let w_off = SlotLayout::of_fixed(&range, dom.len()).array_words(dom.len());
            out = Expr::new(Ty::Enc(sid), ExprKind::ExceptAt { base: out, loc: FieldLoc::Words(w_off), value: one });
        }
        Some(let_in(bind_b, out))
    }

    /// `[s EXCEPT ![i]... = v]` on an encoded sequence: the slots after the
    /// length word updated at `i` if `1 <= i <= Len(s)`, else `s` unchanged
    /// (as in TLC).
    #[allow(clippy::too_many_arguments)]
    fn seq_except(
        &mut self,
        b: Expr,
        key: Expr,
        elem: &Shape,
        max_len: usize,
        keys: &[hir::ExceptKey],
        val: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let Ty::Enc(bsid) = b.ty else { return None };
        let i = self.as_int(key).ok()?;
        let (i, bind_i) = self.share(i);
        let esid = self.sid(elem);
        let slot = SlotLayout::of(elem);
        let old = Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: b.clone(), arg: i.clone(), slot });
        let v = self.except_path(old, &keys[1..], val, env, st)?;
        let lsid = self.sid(&Shape::Int { lo: 0, hi: max_len as i64 });
        let ssid = self.sid(&Shape::Tuple(vec![elem.clone(); max_len].into()));
        let len_word = Expr::new(Ty::Enc(lsid), ExprKind::Slice { base: b.clone(), loc: FieldLoc::Words(0) });
        let tup_slot = SlotLayout::of_fixed(elem, max_len);
        let new = match tup_slot {
            SlotLayout::Bits { top, .. } if top < 64 => {
                let loc = FieldLoc::Bits(BitPos::new(1, 64 - top, top));
                let slots = Expr::new(Ty::Enc(ssid), ExprKind::Slice { base: b.clone(), loc });
                let upd = Expr::new(
                    Ty::Enc(ssid),
                    ExprKind::ExceptIndex {
                        base: slots,
                        arg: i.clone(),
                        map: IndexMap::IntRange { lo: 1, n: max_len as u32 },
                        slot: tup_slot,
                        value: v,
                    },
                );
                Expr::new(Ty::Enc(bsid), ExprKind::Pack { locs: vec![FieldLoc::Words(0), loc].into(), parts: vec![len_word, upd] })
            }
            SlotLayout::Words(_) | SlotLayout::Bits { .. } => {
                let slots = Expr::new(Ty::Enc(ssid), ExprKind::Slice { base: b.clone(), loc: FieldLoc::Words(1) });
                let upd = Expr::new(
                    Ty::Enc(ssid),
                    ExprKind::ExceptIndex {
                        base: slots,
                        arg: i.clone(),
                        map: IndexMap::IntRange { lo: 1, n: max_len as u32 },
                        slot,
                        value: v,
                    },
                );
                Expr::new(Ty::Enc(bsid), ExprKind::Concat(vec![len_word, upd]))
            }
        };
        let len = Expr::new(Ty::Int, ExprKind::SeqLen(b.clone()));
        let inside = and(vec![
            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, i.clone(), int_lit(1))),
            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, i, len)),
        ]);
        Some(let_in(bind_i, Expr::new(Ty::Enc(bsid), ExprKind::If(inside, new, b))))
    }

    /// `except_path` whose first key is a tuple on a product domain.
    #[allow(clippy::too_many_arguments)]
    fn except_product(
        &mut self,
        b: Expr,
        bind_b: Option<(Temp, Expr)>,
        comps: Vec<Expr>,
        keys: &[hir::ExceptKey],
        val: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let Ty::Enc(bsid) = b.ty else { return None };
        let Some(Shape::Fcn { dom, range, .. }) = self.shape_of(b.ty).cloned() else { return None };
        let (pos, valid, binds) = self.product_key(&dom, comps)?;
        let (pos, bind_p) = self.share(pos);
        let rsid = self.sid(&range);
        let slot = SlotLayout::of_fixed(&range, dom.len());
        let map = IndexMap::IntRange { lo: 0, n: dom.len() as u32 };
        let old = Expr::new(Ty::Enc(rsid), ExprKind::Index { base: b.clone(), arg: pos.clone(), map: map.clone(), slot });
        let v = self.except_path(old, &keys[1..], val, env, st)?;
        let upd = Expr::new(Ty::Enc(bsid), ExprKind::ExceptIndex { base: b.clone(), arg: pos, map, slot, value: v });
        // TLC: EXCEPT on a key outside the domain leaves the function unchanged.
        let x = Expr::new(Ty::Enc(bsid), ExprKind::If(valid, upd, b));
        Some(let_in(bind_p.into_iter().chain(binds).chain(bind_b), x))
    }

    /// Element `i` (1-based, unboxed) of an encoded sequence.
    pub(super) fn seq_index(&mut self, s: Expr, i: Expr, elem: &Shape) -> Expr {
        let esid = self.sid(elem);
        let slot = SlotLayout::of(elem);
        Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: s, arg: i, slot })
    }

    /// `Len(s)`.
    pub(super) fn typed_len(&mut self, s: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        if let Some(x) = self.try_const_table_len(s, env, st) {
            return x;
        }
        let s = self.expr(s, env, st);
        if self.is_ref(s.ty) {
            return self.ref_op(crate::ir::RefOp::Len, vec![s]);
        }
        match self.shape_of(s.ty) {
            Some(Shape::Seq { .. }) => return Expr::new(Ty::Int, ExprKind::SeqLen(s)),
            // Fixed-length tuples: a constant (after the operand).
            Some(Shape::Tuple(es)) => {
                let n = es.len() as i64;
                return self.after_eval(s, int_lit(n));
            }
            // A union with tuple / sequence arms: by the arm (any other
            // arm is a runtime error).
            Some(Shape::Union(arms)) if arms.iter().any(|a| matches!(a, Shape::Tuple(_) | Shape::Seq { .. })) => {
                let arms = arms.clone();
                let (u, bind) = self.share(s);
                let tag = self.int_word(u.clone(), 0, arms.len() as i64 - 1);
                let mut x = Expr::new(Ty::Int, ExprKind::Fail("Len of a non-sequence".into()));
                for (i, a) in arms.iter().enumerate().rev() {
                    let len = match a {
                        Shape::Tuple(es) => int_lit(es.len() as i64),
                        Shape::Seq { .. } => {
                            let asid = self.sid(a);
                            Expr::new(
                                Ty::Int,
                                ExprKind::SeqLen(Expr::new(Ty::Enc(asid), ExprKind::Slice { base: u.clone(), loc: FieldLoc::Words(1) })),
                            )
                        }
                        _ => continue,
                    };
                    x = Expr::new(Ty::Int, ExprKind::If(eq(tag.clone(), int_lit(i as i64)), len, x));
                }
                return let_in(bind, x);
            }
            _ => {}
        }
        self.val_op(B::Len, vec![s])
    }

    /// `SubSeq(s, m, n)` on an encoded or value-store sequence.
    pub(super) fn typed_subseq(&mut self, s: &hir::Expr, m: &hir::Expr, n: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let s = self.expr(s, env, st);
        if self.is_ref(s.ty) {
            let (lo, hi) = (self.expr(m, env, st), self.expr(n, env, st));
            let (lo, hi) = (self.as_int(lo).ok()?, self.as_int(hi).ok()?);
            return Some(self.ref_op(crate::ir::RefOp::SubSeq, vec![s, lo, hi]));
        }
        let s = self.as_seq(s)?;
        let Some(Shape::Seq { elem, .. }) = self.shape_of(s.ty).cloned() else { return None };
        let (lo, hi) = (self.expr(m, env, st), self.expr(n, env, st));
        let (lo, hi) = (self.as_int(lo).ok()?, self.as_int(hi).ok()?);
        self.sid(&elem);
        let slot = SlotLayout::of(&elem);
        let ty = s.ty;
        Some(Expr::new(ty, ExprKind::SeqSub { base: s, lo, hi, slot }))
    }

    /// An encoded sequence, or a homogeneous tuple viewed as a sequence.
    pub(super) fn as_seq(&mut self, x: Expr) -> Option<Expr> {
        if let (Ty::Val, Some(v)) = (x.ty, typed::const_of(&x)) {
            return self.const_seq(&v);
        }
        match self.shape_of(x.ty)?.clone() {
            Shape::Seq { .. } => Some(x),
            Shape::Tuple(es) if !es.is_empty() && es.iter().all(|e| *e == es[0]) && !has_dyn_or_ref(&es[0]) => {
                let sid = self.sid(&Shape::Seq { elem: Box::new(es[0].clone()), max_len: es.len() });
                Some(self.coerce_enc(x, sid))
            }
            _ => None,
        }
    }

    /// A constant non-empty sequence encoded as a sequence of its length.
    fn const_seq(&mut self, v: &Value) -> Option<Expr> {
        let Value::Tuple(es) = v else { return None };
        let elem = self.fit_shape(es)?;
        let sid = self.sid(&Shape::Seq { elem: Box::new(elem), max_len: es.len() });
        self.const_words(v, sid)
    }

    /// `DOMAIN f` of an encoded function-like value: a constant for fixed
    /// domains, `1..Len(s)` for sequences, or an encoded `Shape::Set` for maps
    /// (enumerated-witness maps in any mode; interval/dynamic-witness maps only
    /// under extensional `SetMode` so `Exact` preserves `Value::Interval`).
    pub(super) fn typed_domain(&mut self, f: &hir::Expr, env: &LEnv, st: &St, mode: expr::SetMode) -> Option<Expr> {
        let x = self.expr(f, env, st);
        self.typed_domain_of(x, mode)
    }

    /// `DOMAIN f` of the already-lowered operand `x` (so a caller that
    /// evaluated `f` once, such as `\in DOMAIN f`, does not lower it twice).
    pub(super) fn typed_domain_of(&mut self, x: Expr, mode: expr::SetMode) -> Option<Expr> {
        // A domain fixed by the shape: the operand is still evaluated (TLC
        // reports its errors, e.g. a division by zero in an EXCEPT value).
        let fixed = |me: &mut Self, x: Expr, d: Value| me.after_eval(x, val_lit(d));
        if self.is_ref(x.ty) {
            return Some(self.ref_op(crate::ir::RefOp::Domain, vec![x]));
        }
        match self.shape_of(x.ty)?.clone() {
            Shape::Tuple(es) => Some(fixed(self, x, Value::Interval(1, es.len() as i64))),
            // In `SetMode::Exact`, only an enumerated-witness map is guaranteed
            // to have a `Value::Set` domain; an interval or dynamic map can
            // hold a `Value::Tuple` (including `<<>>`) whose `DOMAIN` is
            // `Value::Interval(1, n)`. Under extensional modes (`SetExt`,
            // `ActionIter`), the outer `Interval` vs `Set` witness is
            // unobserved, so any dense or sorted map projects directly to its
            // encoded `Shape::Set` domain.
            Shape::Map { witness, .. } if witness == tlx_layout::FcnWitness::Enumerated || mode.is_extensional() => {
                self.map_domain_set(x, mode.is_extensional())
            }
            Shape::Fcn { dom, witness, key_variants, .. } => {
                use tlx_value::plan::Witness as PW;
                // Defer to runtime when any key's construction witness is
                // dynamic, or when a mixed-witness slot can yield either an
                // interval or an enumerated set depending on its runtime tag.
                if !key_variants.is_empty() {
                    return None;
                }
                let w = match witness {
                    tlx_layout::FcnWitness::Interval => PW::Interval,
                    tlx_layout::FcnWitness::Enumerated => PW::Enumerated,
                    tlx_layout::FcnWitness::Dynamic => {
                        if PW::canonical_of_sorted_keys(dom.iter()).domain_is_interval() {
                            return None;
                        }
                        PW::Enumerated
                    }
                };
                Some(fixed(self, x, w.domain_value(dom.iter())))
            }
            Shape::Record(fs) => {
                let d = Value::set_from(fs.iter().map(|(n, _)| Value::Str(*n)).collect()).ok()?;
                Some(fixed(self, x, d))
            }
            Shape::Seq { .. } => {
                let len = Expr::new(Ty::Int, ExprKind::SeqLen(x));
                Some(Expr::new(Ty::Val, ExprKind::ValOp { op: B::DotDot, args: vec![to_val(int_lit(1)), to_val(len)] }))
            }
            _ => None,
        }
    }

    /// `Head(s)`.
    pub(super) fn typed_head(&mut self, s: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let s = self.expr(s, env, st);
        if self.is_ref(s.ty) {
            return self.ref_op(crate::ir::RefOp::Head, vec![s]);
        }
        if let Some(Shape::Seq { elem, .. }) = self.shape_of(s.ty).cloned() {
            return self.seq_index(s, int_lit(1), &elem);
        }
        self.val_op(B::Head, vec![s])
    }

    /// `Tail(s)`.
    pub(super) fn typed_tail(&mut self, s: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let s = self.expr(s, env, st);
        if self.is_ref(s.ty) {
            return self.ref_op(crate::ir::RefOp::Tail, vec![s]);
        }
        if let Some(Shape::Seq { elem, .. }) = self.shape_of(s.ty).cloned() {
            self.sid(&elem);
            let slot = SlotLayout::of(&elem);
            return Expr::new(s.ty, ExprKind::SeqTail { base: s, slot });
        }
        self.val_op(B::Tail, vec![s])
    }

    /// `a \o b` when one side is an encoded sequence (the other is built in
    /// the same encoding).
    pub(super) fn typed_concat(&mut self, a: &hir::Expr, b: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let (la, lb) = if self.constructs(a, env) {
            let lb = self.expr(b, env, st);
            match lb.ty {
                Ty::Enc(sid) if self.preserves_lazy_into(a, env, self.typing.shape(sid), st) => (self.operand_into(a, env, st, sid), lb),
                _ => {
                    // `b` untyped on its own (e.g. a recursive operator whose
                    // result representation is not inferred): into `a`'s.
                    let la = self.expr(a, env, st);
                    match la.ty {
                        Ty::Enc(sid)
                            if !matches!(&*lb.kind, ExprKind::Const(_)) && self.preserves_lazy_into(b, env, self.typing.shape(sid), st) =>
                        {
                            let lb = self.expr_into(b, env, st, sid);
                            (la, lb)
                        }
                        _ => (la, lb),
                    }
                }
            }
        } else {
            let la = self.expr(a, env, st);
            match la.ty {
                Ty::Enc(sid) if self.preserves_lazy_into(b, env, self.typing.shape(sid), st) => {
                    let lb = self.operand_into(b, env, st, sid);
                    (la, lb)
                }
                _ => {
                    let lb = self.expr(b, env, st);
                    (la, lb)
                }
            }
        };
        // A constant operand: in the other operand's encoding if it fits.
        let (la, lb) = match (la.ty, lb.ty) {
            (Ty::Enc(sid), Ty::Val) => {
                let lb = typed::const_of(&lb)
                    .filter(|v| !typed::has_non_reducible_lazy_set(v))
                    .and_then(|v| self.const_words(&v, sid))
                    .unwrap_or(lb);
                (la, lb)
            }
            (Ty::Val, Ty::Enc(sid)) => {
                let la = typed::const_of(&la)
                    .filter(|v| !typed::has_non_reducible_lazy_set(v))
                    .and_then(|v| self.const_words(&v, sid))
                    .unwrap_or(la);
                (la, lb)
            }
            _ => (la, lb),
        };
        if self.is_ref(la.ty) || self.is_ref(lb.ty) {
            let can_ref = |x: &Expr| {
                self.is_ref(x.ty)
                    || matches!(x.ty, Ty::Enc(_) | Ty::Int | Ty::Bool)
                    || typed::const_of(x).is_some_and(|v| !typed::has_non_reducible_lazy_set(&v))
            };
            if can_ref(&la) && can_ref(&lb) {
                let (ra, rb) = (self.as_handle(la), self.as_handle(lb));
                return self.ref_op(crate::ir::RefOp::Concat, vec![ra, rb]);
            }
        }
        if la.ty != Ty::Val || lb.ty != Ty::Val {
            if let (Some(sa), Some(sb)) = (self.as_seq(la.clone()), self.as_seq(lb.clone())) {
                if let (Some(Shape::Seq { elem: ea, max_len: ma }), Some(Shape::Seq { elem: eb, max_len: mb })) =
                    (self.shape_of(sa.ty).cloned(), self.shape_of(sb.ty).cloned())
                {
                    let ej = if ea == eb { (*ea).clone() } else { ea.join(&eb) };
                    if !matches!(ej, Shape::Dyn | Shape::Never | Shape::Ref(_)) && !has_dyn_or_ref(&ej) {
                        if let Shape::Union(arms) = &ej {
                            for arm in arms.iter() {
                                self.sid(arm);
                            }
                        }
                        // Room for both operands.
                        let max_len = ma + mb;
                        let sid = self.sid(&Shape::Seq { elem: Box::new(ej.clone()), max_len });
                        let mark = self.frame.snapshot();
                        let (a2, b2) = (self.coerce_enc(sa, sid), self.coerce_enc(sb, sid));
                        let ok = !matches!(&*a2.kind, ExprKind::Convert(y) if matches!(y.ty, Ty::Enc(_) | Ty::Val))
                            && !matches!(&*b2.kind, ExprKind::Convert(y) if matches!(y.ty, Ty::Enc(_) | Ty::Val));
                        if ok {
                            self.sid(&ej);
                            let slot = SlotLayout::of(&ej);
                            return Expr::new(Ty::Enc(sid), ExprKind::SeqConcat { a: a2, b: b2, slot, max_len: max_len as u32 });
                        }
                        self.frame.restore(mark);
                    }
                }
            }
        }
        self.val_op(B::Concat, vec![la, lb])
    }

    /// An operand of `\o` in the encoding of the other operand's shape
    /// `sid`, unless it is a constant that shape cannot hold (`<< <<1, 2>> >>`
    /// before a sequence of 1-tuples): that encoding would fail on every
    /// evaluation, so the operand keeps its own representation and the
    /// two are joined below (or concatenated as values).
    fn operand_into(&mut self, x: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Expr {
        let mark = self.frame.snapshot();
        let into = self.expr_into(x, env, st, sid);
        if !matches!(&*into.kind, ExprKind::Fail(_)) {
            return into;
        }
        self.frame.restore(mark);
        self.expr(x, env, st)
    }

    /// `Append(s, x)`.
    pub(super) fn typed_append(&mut self, s: &hir::Expr, x: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let s = self.expr(s, env, st);
        if self.is_ref(s.ty) {
            let Ty::Enc(rsid) = s.ty else { unreachable!() };
            if self.preserves_lazy_into(x, env, self.typing.shape(rsid), st) {
                let x = self.ref_expr(x, env, st);
                return self.ref_op(crate::ir::RefOp::Append, vec![s, x]);
            }
        } else if let Some(Shape::Seq { elem, max_len }) = self.shape_of(s.ty).cloned() {
            if self.preserves_lazy_into(x, env, &elem, st) {
                let esid = self.sid(&elem);
                let slot = SlotLayout::of(&elem);
                let x = self.expr_into(x, env, st, esid);
                return Expr::new(s.ty, ExprKind::SeqAppend { base: s, value: x, slot, max_len: max_len as u32 });
            }
        }
        let x = self.expr(x, env, st);
        self.val_op(B::Append, vec![s, x])
    }
}

pub(super) fn has_dyn_or_ref(s: &Shape) -> bool {
    let mut found = matches!(s, Shape::Dyn | Shape::Ref(_));
    if !found {
        s.for_each_child(|c| found |= has_dyn_or_ref(c));
    }
    found
}
