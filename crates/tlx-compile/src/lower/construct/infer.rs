//! Targetless bottom-up shape inference (`common_shape`) and typed
//! function/product construction without a predetermined target shape.

use tlx_layout::layout::bitset_universe;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars};
use tlx_value::{Sym, Value};

use super::super::*;

impl Lowerer<'_> {
    /// `[x \in D |-> body]` without a target encoding, for a constant
    /// (enumerated or interval) domain: the range encoding is inferred from
    /// the bodies, preserving TLC's construction witness (`Tuple` only for
    /// `1..n` intervals, `Fcn` with `Interval` for other intervals, `Fcn` with
    /// `Enumerated` for enumerated sets).
    pub(in crate::lower) fn typed_fn_construct(&mut self, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let [b] = bounds else { return None };
        if !binders::single_binder(b) {
            return None;
        }
        let Some(dv) = self.const_domain(&b.set, env, st) else {
            let BoundVars::Many(ls) = &b.vars else { return None };
            return self
                .interval_fn_construct(bounds, ls[0], &b.set, body, env, st)
                .or_else(|| self.bitset_fn_construct(bounds, ls[0], &b.set, body, env, st));
        };
        if !matches!(dv, Value::Set(_) | Value::Interval(..)) {
            return None; // a lazy function in TLC
        }
        let dom = consts::with_const_fuel(|| tlx_value::ops::enumerate_normalized(&dv)).ok()?;
        if dom.is_empty() || dom.len() > 64 || !tlx_layout::shape::fcn_dom_inert(&dom) {
            return None;
        }
        let keep_lazy = self.keep_lazy;
        if keep_lazy && (self.volatile_expr(body, env) || self.expr_makes_strings(body, env)) {
            return None;
        }
        let mark = self.frame.snapshot();
        let mut xs = Vec::new();
        for k in &dom {
            let Some(env2) = binders::bind_const(&b.vars, k, env) else {
                self.frame.restore(mark);
                return None;
            };
            // Eager full-domain construction always materializes `body` strictly;
            // under `keep_lazy`, require every point to be provably total and
            // free of lazy callables so partial functions fall back lazily.
            let x = self.with_keep_lazy(false, |this| this.expr(body, &env2, st));
            if self.expr_unwind {
                return None;
            }
            if x.ty == Ty::Val && !matches!(&*x.kind, ExprKind::Const(_)) {
                self.frame.restore(mark);
                return None;
            }
            if keep_lazy && (!self.total_filter_predicate(&x) || matches!(&*x.kind, ExprKind::Const(v) if v.has_lazy_callable())) {
                self.frame.restore(mark);
                return None;
            }
            xs.push(x);
        }
        let Some(range) = self.common_shape(&mut xs) else {
            self.frame.restore(mark);
            return None;
        };
        if keep_lazy && !self.preserves_lazy_into(body, env, &range, st) {
            self.frame.restore(mark);
            return None;
        }
        let rsid = self.sid(&range);
        if SlotLayout::of(&range).array_words(dom.len()) > 1 << 12 {
            self.frame.restore(mark);
            return None;
        }
        let parts: Vec<Expr> = xs.into_iter().map(|x| self.coerce_enc(x, rsid)).collect();
        if parts.iter().any(|p| matches!(&*p.kind, ExprKind::Convert(_)) && p.ty == Ty::Enc(rsid) && !self.is_scalar_conv(p)) {
            self.frame.restore(mark);
            return None;
        }
        let shape = match dv {
            Value::Interval(1, _) => Shape::Tuple(vec![range; dom.len()].into()),
            Value::Interval(..) => Shape::Fcn {
                dom: dom.into(),
                range: Box::new(range),
                witness: tlx_layout::FcnWitness::Interval,
                key_variants: Arc::from([]),
            },
            _ => Shape::Fcn {
                dom: dom.into(),
                range: Box::new(range),
                witness: tlx_layout::FcnWitness::Enumerated,
                key_variants: Arc::from([]),
            },
        };
        let sid = self.sid(&shape);
        Some(self.pack_shape(sid, parts))
    }

    /// A tuple / record literal without a target encoding: its components
    /// in their own encodings (booleans, integers of known bounds), else
    /// (tuples) a boxed tuple of the lowered components.
    pub(in crate::lower) fn typed_product(&mut self, comps: &[(Option<Sym>, hir::Expr)], env: &LEnv, st: &St) -> Option<Expr> {
        let is_record = comps.first()?.0.is_some();
        let mut xs: Vec<Expr> = Vec::new();
        for (_, e) in comps {
            let x = self.expr(e, env, st);
            if is_record && x.ty == Ty::Val && !matches!(&*x.kind, ExprKind::Const(_)) {
                return None;
            }
            xs.push(x);
        }
        let mut shapes = Vec::new();
        let mut parts = Vec::new();
        let mut typed = true;
        for x in &xs {
            let sh = match x.ty {
                Ty::Enc(s) => Some(self.typing.shape(s).clone()),
                Ty::Bool => Some(Shape::Bool),
                // An integer of unknown range in a record: any TLC integer
                // (e.g. the numerators of DyadicRationals sums, whose
                // inferred ranges multiply). Records have no boxed fallback.
                Ty::Int => match self.int_range(x) {
                    Some((lo, hi)) => Some(Shape::Int { lo, hi }),
                    None if is_record => Some(Shape::Int { lo: i32::MIN as i64, hi: i32::MAX as i64 }),
                    None => None,
                },
                // A constant component: a shape holding it (preferably one
                // of the state's atom universes).
                Ty::Val => match &*x.kind {
                    ExprKind::Const(v) => self.fit_shape(std::slice::from_ref(v)),
                    _ => None,
                },
            };
            match sh {
                Some(sh) => {
                    let sid = self.sid(&sh);
                    parts.push(self.coerce_enc(x.clone(), sid));
                    shapes.push(sh);
                }
                None => typed = false,
            }
        }
        if !typed {
            return (!is_record).then(|| Expr::new(Ty::Val, ExprKind::Tuple(xs.into_iter().map(to_val).collect())));
        }
        if !is_record {
            let sid = self.sid(&Shape::Tuple(shapes.into()));
            return Some(self.pack_shape(sid, parts));
        }
        // Records: fields in name order (the evaluation order of the
        // literal is kept by binding the components first).
        let names: Vec<Sym> = comps.iter().map(|(n, _)| n.unwrap()).collect();
        let mut order: Vec<usize> = (0..names.len()).collect();
        order.sort_by_key(|&i| names[i]);
        if order.windows(2).any(|w| names[w[0]] == names[w[1]]) {
            return None;
        }
        let mut binds = Vec::new();
        let mut shared = Vec::new();
        for p in parts {
            let (p, b) = self.share(p);
            binds.push(b);
            shared.push(p);
        }
        let fields: Vec<(Sym, Shape)> = order.iter().map(|&i| (names[i], shapes[i].clone())).collect();
        let sid = self.sid(&Shape::Record(fields.into()));
        let body = self.pack_shape(sid, order.iter().map(|&i| shared[i].clone()).collect());
        Some(let_in(binds.into_iter().rev().flatten(), body))
    }

    /// `[x \in lo..hi |-> body]` with computed bounds of known ranges: a map
    /// over the integers the bounds allow, the range encoding inferred from
    /// the body (every element is built, as the interpreter does). Under
    /// `keep_lazy`, requires `body` to be non-volatile, string-free, provably
    /// total across the key range, and lazy-preserving so partial functions
    /// fall back lazily while total sequence/function constructors stay typed.
    fn interval_fn_construct(
        &mut self,
        bounds: &[hir::Bound],
        l: LocalId,
        set: &hir::Expr,
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let keep_lazy = self.keep_lazy;
        if keep_lazy && (self.volatile_expr(body, env) || self.expr_makes_strings(body, env)) {
            return None;
        }
        let mark = self.frame.snapshot();
        let s = self.expr(set, env, st);
        if self.expr_unwind {
            return None;
        }
        let ExprKind::ValOp { op: B::DotDot, args } = &*s.kind else {
            self.frame.restore(mark);
            return None;
        };
        if self.ip.is_builtin_overridden(B::DotDot) {
            self.frame.restore(mark);
            return None;
        }
        let (Ok(lo), Ok(hi)) = (self.as_int(args[0].clone()), self.as_int(args[1].clone())) else {
            self.frame.restore(mark);
            return None;
        };
        let (Some((klo, _)), Some((_, khi))) = (self.int_range(&lo), self.int_range(&hi)) else {
            self.frame.restore(mark);
            return None;
        };
        if khi < klo || khi - klo >= 1024 {
            self.frame.restore(mark);
            return None;
        }
        // The range encoding of the body, for a key of the possible range.
        let t = self.temp(Ty::Int);
        self.temp_ranges.insert(t, (klo, khi));
        let probe = self.with_keep_lazy(false, |this| this.expr(body, &env.bind(l, LBind::Ir(temp_ref(Ty::Int, t))), st));
        if self.expr_unwind {
            return None;
        }
        if keep_lazy && !self.total_filter_predicate(&probe) {
            self.frame.restore(mark);
            return None;
        }
        let range = match probe.ty {
            Ty::Enc(sid) => self.typing.shape(sid).clone(),
            Ty::Bool => Shape::Bool,
            Ty::Int => {
                let Some((a, b)) = self.int_range(&probe) else {
                    self.frame.restore(mark);
                    return None;
                };
                Shape::Int { lo: a, hi: b }
            }
            Ty::Val => {
                self.frame.restore(mark);
                return None;
            }
        };
        let sid = self.sid(&Shape::Map {
            key: Box::new(Shape::Int { lo: klo, hi: khi }),
            range: Box::new(range.clone()),
            max_card: (khi - klo + 1) as usize,
            witness: tlx_layout::FcnWitness::Interval,
        });
        if self.words(sid) > 1 << 12 || !self.preserves_lazy_into(body, env, &range, st) {
            self.frame.restore(mark);
            return None;
        }
        let out = self.map_build_into(bounds, body, env, st, sid);
        if out.is_none() && !self.expr_unwind {
            self.frame.restore(mark);
        }
        out
    }

    /// `[x \in S |-> body]` over a runtime encoded bitset `S` with an
    /// enumerated domain witness: builds a `Shape::Map` over `S`'s element
    /// universe with range shape inferred from `body`. Declines under
    /// `keep_lazy` (where TLC evaluates only the applied point), when `body`
    /// has observable evaluation (volatile builtins or string creation), or
    /// when `tlx_layout::shape::map_shape` rejects the key/range (e.g.
    /// set-valued keys whose bitset rank order differs from TLC order, or
    /// maps exceeding `MAX_MAP_WORDS`).
    fn bitset_fn_construct(
        &mut self,
        bounds: &[hir::Bound],
        l: LocalId,
        set: &hir::Expr,
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        if self.keep_lazy || self.volatile_expr(body, env) || self.expr_makes_strings(body, env) {
            return None;
        }
        if self.domain_witness(set, env, st) != Some(tlx_layout::FcnWitness::Enumerated) {
            return None;
        }
        let mark = self.frame.snapshot();
        let s = self.expr(set, env, st);
        let s = self.set_operand(s);
        let Some(Shape::Set { elem, .. }) = self.shape_of(s.ty).cloned() else {
            self.frame.restore(mark);
            return None;
        };
        let Some(u) = bitset_universe(&elem) else {
            self.frame.restore(mark);
            return None;
        };
        if u == 0 || u > 1024 || !rankable(&elem) {
            self.frame.restore(mark);
            return None;
        }
        let esid = self.sid(&elem);
        let t = self.temp(Ty::Enc(esid));
        let probe = self.expr(body, &env.bind(l, LBind::Ir(temp_ref(Ty::Enc(esid), t))), st);
        let range = match probe.ty {
            Ty::Enc(sid) => Some(self.typing.shape(sid).clone()),
            Ty::Bool => Some(Shape::Bool),
            Ty::Int => self.int_range(&probe).map(|(a, b)| Shape::Int { lo: a, hi: b }),
            Ty::Val => None,
        };
        self.frame.restore(mark);
        let range = range?;
        let shape = tlx_layout::shape::map_shape(*elem, range.clone(), u as usize, tlx_layout::FcnWitness::Enumerated);
        tlx_layout::layout::MapDims::of(&shape)?;
        let sid = self.sid(&shape);
        if !self.preserves_lazy_into(body, env, &range, st) {
            return None;
        }
        self.map_build_into(bounds, body, env, st, sid)
    }

    /// A conversion into an encoding that compiled code performs natively
    /// (an unboxed integer / boolean into its scalar encoding).
    fn is_scalar_conv(&self, p: &Expr) -> bool {
        match &*p.kind {
            ExprKind::Convert(x) => matches!(x.ty, Ty::Int | Ty::Bool),
            _ => true,
        }
    }

    /// One shape describing the values of all of `xs` (lowered values):
    /// a common encoding (scalars re-encoded to their join), booleans, or
    /// integers of statically known bounds. Re-encodes `xs` as needed.
    pub(in crate::lower) fn common_shape(&mut self, xs: &mut [Expr]) -> Option<Shape> {
        // Mixed representations of scalars: unbox booleans and integers.
        if xs.iter().any(|x| x.ty != xs[0].ty) {
            for x in xs.iter_mut() {
                if matches!(self.shape_of(x.ty), Some(Shape::Bool)) {
                    *x = either(self.as_bool(x.clone()));
                } else if matches!(self.shape_of(x.ty), Some(Shape::Int { .. })) {
                    *x = either(self.as_int(x.clone()));
                }
            }
        }
        let first = xs.iter().find(|x| !(x.ty == Ty::Val && matches!(&*x.kind, ExprKind::Const(_))))?.ty;
        match first {
            Ty::Bool if xs.iter().all(|x| x.ty == Ty::Bool) => Some(Shape::Bool),
            Ty::Int if xs.iter().all(|x| x.ty == Ty::Int || matches!(&*x.kind, ExprKind::Const(Value::Int(_)))) => {
                let mut r: Option<(i64, i64)> = None;
                for x in xs.iter() {
                    // (Unknown bounds: any TLC integer; the encoding keeps
                    // the numeric order, which is TLC's.)
                    let (lo, hi) = self.int_range(x).unwrap_or((i32::MIN as i64, i32::MAX as i64));
                    r = Some(r.map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi))));
                }
                let (lo, hi) = r?;
                Some(Shape::Int { lo, hi })
            }
            Ty::Enc(s0) => {
                let mut j = s0;
                for x in xs.iter() {
                    match x.ty {
                        Ty::Enc(s) if s == j => {}
                        Ty::Enc(s) => j = self.joined_scalarish(j, s)?,
                        Ty::Val if matches!(&*x.kind, ExprKind::Const(_)) => {}
                        _ => return None,
                    }
                }
                for x in xs.iter_mut() {
                    if x.ty != Ty::Enc(j) {
                        let y = match &*x.kind {
                            ExprKind::Const(v) if !typed::has_non_reducible_lazy_set(v) => self.const_words(v, j)?,
                            ExprKind::Const(_) => return None,
                            _ => self.recode_to(x.clone(), j)?,
                        };
                        *x = y;
                    }
                }
                Some(self.typing.shape(j).clone())
            }
            _ => None,
        }
    }
}
