//! Set membership `x \in S`. In order of preference:
//! - structurally by the syntax of `S` without building it (`member_hir`);
//! - against a constant `S`, compiled by the structure of the set and of
//!   `x`'s encoding (`member_const`): slot-wise for function, record and
//!   product sets, comparisons for intervals, rank masks for enumerations
//!   of scalars;
//! - bitset or sorted-array lookup in an encoded `S`;
//! - the boxed builtin.

use tlx_layout::layout::bitset_universe;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, ExprKind as H};
use tlx_value::{LazySet, Value};

use super::sets::is_composite_bitset_elem;
use super::*;

impl Lowerer<'_> {
    /// `x \in set`.
    pub(super) fn typed_in(&mut self, x: &hir::Expr, set: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        // `x \in DOMAIN f` on a stored function is the store's `InDomain`
        // operation, without building the domain set (`RefOp::Domain` +
        // `Member` still covers every other operand, and `InDomain` is what
        // all three backends execute inline).
        if let Some((p, penv)) = self.peel(set, env) {
            if let H::Builtin { op: B::Domain, args } = &*p.kind {
                if args.len() == 1 && !self.ip.is_builtin_overridden(B::Domain) {
                    if let Some(m) = self.try_const_table_in_domain(x, &args[0], env, &penv, st) {
                        return m;
                    }
                    let f = self.expr(&args[0], &penv, st);
                    if self.is_ref(f.ty) {
                        return self.ref_member(x, f, true, env, st);
                    }
                    if let Some(domain) = self.typed_domain_of(f.clone(), expr::SetMode::SetExt) {
                        return self.member(x, env, domain, st);
                    }
                    // No typed domain (a boxed value): evaluate the operand
                    // once, as a boxed `DOMAIN`, and test membership in it.
                    let domain = self.val_op(B::Domain, vec![f]);
                    let xl = self.expr(x, env, st);
                    return self.member_lowered(xl, Some(x), domain, env, st);
                }
            }
        }
        match self.member_hir(x, env, set, env, st, 0) {
            Some(m) => m,
            None => {
                let set = self.extensional_set_expr(set, env, st);
                self.member(x, env, set, st)
            }
        }
    }

    /// `x \in set` with `set` already lowered.
    fn member(&mut self, x: &hir::Expr, env: &LEnv, set: Expr, st: &St) -> Expr {
        if self.is_ref(set.ty) {
            return self.ref_member(x, set, false, env, st);
        }
        let xl = self.expr(x, env, st);
        self.member_lowered(xl, Some(x), set, env, st)
    }

    /// Membership of a lowered `x` (whose source, if given, may be lowered
    /// again into the element encoding) in a lowered set.
    pub(super) fn member_lowered(&mut self, x: Expr, src: Option<&hir::Expr>, set: Expr, env: &LEnv, st: &St) -> Expr {
        // A constant set or dynamic interval under bindings (e.g.
        // `x \in DOMAIN f[k]` or `LET s == p * k IN s .. (s + k - 1)`):
        // evaluate `x` first, then the bindings, then membership.
        if matches!(&*set.kind, ExprKind::Let { .. }) {
            let mut binds = Vec::new();
            let mut body = set.clone();
            while let ExprKind::Let { temp, value, body: b } = &*body.kind {
                binds.push((*temp, value.clone()));
                body = b.clone();
            }
            if matches!(&*body.kind, ExprKind::Const(_))
                || (!self.ip.is_builtin_overridden(B::DotDot) && matches!(&*body.kind, ExprKind::ValOp { op: B::DotDot, .. }))
            {
                let (xs, bind_x) = self.share(x);
                binds.reverse();
                let m = self.member_lowered(xs, src, body, env, st);
                return let_in(binds.into_iter().chain(bind_x), m);
            }
        }
        let set = self.set_operand(set);
        let set = self.strip_set_witness(set);
        if !self.ip.is_builtin_overridden(B::Subset) {
            if let ExprKind::ValOp { op: B::Subset, args } = &*set.kind {
                let base = match &*args[0].kind {
                    ExprKind::Convert(inner) if args[0].ty == Ty::Val => inner.clone(),
                    _ => args[0].clone(),
                };
                if let Some(m) = self.native_bit_subset(&x, &base) {
                    return m;
                }
            }
        }
        // A constant outside the element shape of an encoded set is in no
        // value of it (e.g. `[type |-> "Prepared", vi |-> h]` for an `h` that
        // never occurs in that field), when TLC can compare it with every
        // element (otherwise the boxed membership reports the error).
        if let (ExprKind::Const(v), Some(Shape::Set { elem, .. })) = (&*x.kind, self.shape_of(set.ty)) {
            if let Ok(n) = v.normalize() {
                if !elem.contains_semantic(&n) && typed::shapes_comparable(&Shape::of(&n), elem) {
                    let (_, bind) = self.share(set);
                    return let_in(bind, bool_lit(false));
                }
            }
        }
        // The structural tests may decide by `x`'s shape alone (e.g. a
        // tuple of another length is in no product): `x` is evaluated
        // first all the same (see `after_eval`).
        // (Repeated: only an infallible slice of a variable or temp, not
        // a computed application.)
        let typed_mark = self.frame.snapshot();
        let (xs, bind) = if self.cannot_fail(&x) && is_slice_path(&x) { (x.clone(), None) } else { self.share(x.clone()) };
        let typed = match (xs.ty, &*set.kind) {
            (Ty::Enc(sid), ExprKind::Const(v)) => self.member_const(&xs, sid, v, 0),
            (Ty::Int, ExprKind::Const(v)) => self.member_const_int(&xs, v),
            _ if matches!(self.shape_of(xs.ty), Some(Shape::Dyn))
                && matches!(self.shape_of(set.ty), Some(Shape::Set { elem, .. }) if matches!(**elem, Shape::Int { .. })) =>
            {
                let xi = Expr::new(Ty::Int, ExprKind::Convert(xs.clone()));
                self.bit_rank(&set, &xi, true).map(|rank| Expr::new(Ty::Bool, ExprKind::BitMember { set: set.clone(), rank }))
            }
            // x \in lo..hi with computed bounds.
            (_, ExprKind::ValOp { op: B::DotDot, args }) if !self.ip.is_builtin_overridden(B::DotDot) => {
                match (self.as_int(args[0].clone()), self.as_int(args[1].clone())) {
                    (Ok(lo), Ok(hi)) => self.member_dotdot_expr(&xs, lo, hi),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(m) = typed {
            return let_in(bind, m);
        }
        self.frame.restore(typed_mark);
        let x = match (src, self.shape_of(set.ty).cloned()) {
            (Some(e), Some(Shape::Set { elem, .. }))
                if bitset_universe(&elem).is_some()
                    && !elem.is_scalar()
                    && rankable(&elem)
                    && self.constructs(e, env)
                    && (x.ty == Ty::Val || self.shape_of(x.ty).is_some_and(|xs| tlx_layout::infer::bound_covers(&elem, xs))) =>
            {
                let esid = self.sid(&elem);
                if x.ty == Ty::Enc(esid) {
                    x
                } else {
                    self.expr_into(e, env, st, esid)
                }
            }
            _ => x,
        };
        // Check the original universe before recoding into a narrower one:
        // an absent but comparable atom is false, not a conversion failure.
        // Runtime tables preserve normalized-set binary-search errors too.
        if let Some(Shape::Set { elem, .. }) = self.shape_of(set.ty) {
            let xs = match x.ty {
                Ty::Enc(_) => self.shape_of(x.ty).cloned(),
                Ty::Int => Some(Shape::Int { lo: 0, hi: 0 }),
                Ty::Bool => Some(Shape::Bool),
                _ => None,
            };
            if xs.is_some_and(|xs| !typed::shapes_comparable(&xs, elem)) {
                return self.atom_bitset_member(&x, &set).unwrap_or_else(|| self.val_op(B::In, vec![x, set]));
            }
        }
        // Rank directly against the bitset before attempting fallible recode /
        // union-arm coercions so wider or partial-overlap shapes return `-1`
        // (`false`) natively without a runtime layout miss. Backends evaluate
        // `BitMember.set` before `BitMember.rank`, so evaluate a fallible `x`
        // ahead of a fallible `set` to preserve TLC's LHS-before-RHS order.
        let rank_mark = self.frame.snapshot();
        let (rx, bind_rx) = if !self.cannot_fail(&x) && !self.cannot_fail(&set) { self.share(x.clone()) } else { (x.clone(), None) };
        if let Some(rank) = self.bit_rank(&set, &rx, true) {
            return let_in(bind_rx, Expr::new(Ty::Bool, ExprKind::BitMember { set, rank }));
        }
        self.frame.restore(rank_mark);
        // An encoded element of another scalar(-ish) / arm encoding: bring it
        // into the set's element encoding for sorted-set / sorted-map lookup.
        let x = match (x.ty, self.shape_of(set.ty).cloned()) {
            (Ty::Enc(xs), Some(Shape::Set { elem, .. })) => {
                let esid = self.sid(&elem);
                if xs != esid {
                    self.recode(&x, esid).or_else(|| self.union_arm_coerce(&x, esid)).unwrap_or(x)
                } else {
                    x
                }
            }
            _ => x,
        };
        if let Some(m) = self.peel_sorted_map_domain(&set) {
            if let Some((key, _, _, _, _)) = self.sorted_map_info(m.ty) {
                let xs = match x.ty {
                    Ty::Enc(_) => self.shape_of(x.ty).cloned(),
                    Ty::Int => Some(Shape::Int { lo: 0, hi: 0 }),
                    Ty::Bool => Some(Shape::Bool),
                    _ => None,
                };
                if xs.is_some_and(|xs| !typed::shapes_comparable(&xs, &key)) {
                    return self.val_op(B::In, vec![x, set]);
                }
                let ksid = self.sid(&key);
                if let ExprKind::Const(v) = &*x.kind {
                    match self.const_words_semantic(v, ksid) {
                        Some(cw) => return Expr::new(Ty::Bool, ExprKind::SortedMapMember { base: m, key: cw }),
                        None => {
                            if v.normalize().is_ok_and(|n| typed::comparable(&key, &n)) {
                                let (_, bind_m) = self.share(m);
                                return let_in(bind_m, bool_lit(false));
                            }
                            return self.val_op(B::In, vec![x, set]);
                        }
                    }
                }
                let key = match src {
                    Some(e) if x.ty != Ty::Enc(ksid) && self.constructs(e, env) => self.expr_into(e, env, st, ksid),
                    _ => self.sorted_map_coerce_key(&key, x),
                };
                let (key, bind_key) = if !self.cannot_fail(&key) && !self.cannot_fail(&m) { self.share(key) } else { (key, None) };
                return let_in(bind_key, Expr::new(Ty::Bool, ExprKind::SortedMapMember { base: m, key }));
            }
        }
        match self.sorted_elem(set.ty) {
            Some((esid, ew, _)) => {
                let elem = match src {
                    Some(e) if x.ty != Ty::Enc(esid) && self.constructs(e, env) => self.expr_into(e, env, st, esid),
                    _ => self.coerce_enc(x, esid),
                };
                let (elem, bind_elem) = if !self.cannot_fail(&elem) && !self.cannot_fail(&set) { self.share(elem) } else { (elem, None) };
                let_in(bind_elem, Expr::new(Ty::Bool, ExprKind::SortedMember { set, elem, elem_words: ew }))
            }
            None => self.val_op(B::In, vec![x, set]),
        }
    }

    /// A small runtime atom set has finitely many masks. Evaluate membership
    /// on the entire normalized set: OR-ing element equalities would change
    /// binary-search error behavior. Bound the product before enumerating it.
    fn atom_bitset_member(&mut self, x: &Expr, set: &Expr) -> Option<Expr> {
        let Shape::Atom(atoms) = self.shape_of(x.ty)? else { return None };
        let Shape::Set { elem, max_card, .. } = self.shape_of(set.ty)? else { return None };
        let Shape::Atom(elements) = &**elem else { return None };
        if elements.len() > 12 {
            return None;
        }
        let masks = 1usize << elements.len();
        let entries = atoms.len().checked_mul(masks)?;
        if entries == 0 || entries > 4096 {
            return None;
        }
        let sets: Vec<_> = (0..masks)
            .map(|mask| {
                if mask.count_ones() as usize > *max_card {
                    return None;
                }
                Value::set_from(elements.iter().enumerate().filter(|(i, _)| mask & (1 << i) != 0).map(|(_, a)| a.clone()).collect()).ok()
            })
            .collect();
        let table = atoms
            .iter()
            .flat_map(|a| sets.iter().map(move |s| s.as_ref().and_then(|s| tlx_value::ops::member(a, s).ok()).map_or(-1, i32::from)))
            .collect();
        let atom = Expr::new(Ty::Int, ExprKind::Rank(x.clone()));
        let mask = self.int_word(set.clone(), 0, masks as i64 - 1);
        let row = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Mul, atom, int_lit(masks as i64)));
        let index = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, row, mask));
        Some(self.truth_error_table(index, table))
    }

    /// Structural membership `x \in set` by the syntax of `set`, without
    /// building it: `F[a]` for a function constructor `F` (lazy, like TLC's
    /// FcnLambdaValue, with the domain check), and `{f(m) : m \in S}` as a
    /// filter over `S` (every `f(m)` is evaluated, as TLC builds the set).
    fn member_hir(&mut self, x: &hir::Expr, xenv: &LEnv, set: &hir::Expr, senv: &LEnv, st: &St, depth: usize) -> Option<Expr> {
        if depth > 8 {
            return None;
        }
        let (set, senv) = self.peel_call(set, senv)?;
        match &*set.kind {
            H::FnApp { func, args } if args.len() == 1 => {
                let (f, fenv) = self.peel(func, &senv)?;
                let H::FnConstruct { bounds, body } = &*f.kind else { return None };
                let [b] = &bounds[..] else { return None };
                let BoundVars::Many(vs) = &b.vars else { return None };
                let [v] = &vs[..] else { return None };
                let was_unwinding = self.expr_unwind;
                let mark = self.frame.snapshot();
                let a = self.expr(&args[0], &senv, st);
                if self.expr_unwind {
                    self.frame.restore(mark);
                    return None;
                }
                let t = self.temp(a.ty);
                let ta = temp_ref(a.ty, t);
                let dom = self.with_keep_lazy(true, |this| this.expr(&b.set, &fenv, st));
                if self.expr_unwind {
                    self.frame.restore(mark);
                    if !was_unwinding && !self.keep_lazy {
                        self.expr_unwind = false;
                    }
                    return None;
                }
                let in_dom = self.member_lowered(ta.clone(), None, dom, &fenv, st);
                if self.expr_unwind || in_dom.ty != Ty::Bool {
                    self.frame.restore(mark);
                    return None;
                }
                let benv = fenv.bind(*v, LBind::Ir(ta));
                let inner = match self.member_hir(x, xenv, body, &benv, st, depth + 1) {
                    Some(m) => m,
                    None => {
                        let s = self.expr(body, &benv, st);
                        self.member(x, xenv, s, st)
                    }
                };
                let fail = Expr::new(Ty::Bool, ExprKind::Fail("Attempted to apply function to an argument not in its domain.".into()));
                let checked = Expr::new(Ty::Bool, ExprKind::If(in_dom, to_bool(inner), fail));
                Some(let_in([(t, a)], checked))
            }
            H::Builtin { op: B::Subset, args } if args.len() == 1 && !self.ip.is_builtin_overridden(B::Subset) => {
                // x \in SUBSET T <=> x \subseteq T.
                let xl = self.expr(x, xenv, st);
                if self.const_value(&args[0], &senv).is_none() {
                    if let Some(m) = self.member_space_hir(xl.clone(), &set, &senv, st, depth) {
                        return Some(m);
                    }
                }
                self.subseteq_lowered(xl, &args[0], &senv, st)
            }
            H::SetEnum(es) if !es.is_empty() && es.len() <= 8 && self.const_value(&set, &senv).is_none() => {
                // x \in {a, b, ...} <=> x = a \/ x = b \/ ... (without building the set).
                let xl = self.expr(x, xenv, st);
                if xl.ty == Ty::Val {
                    return None;
                }
                let t = self.temp(xl.ty);
                let tx = temp_ref(xl.ty, t);
                let mut binds = vec![(t, xl)];
                let mut parts = Vec::with_capacity(es.len());
                for e in es {
                    // Construct every element before membership starts, but
                    // compare only until the first match (SetEnumValue).
                    let y = self.expr(e, &senv, st);
                    let (y, bind) = self.share(y);
                    binds.extend(bind);
                    parts.push(to_bool(self.typed_eq(y, tx.clone())));
                }
                Some(let_in(binds.into_iter().rev(), or(parts)))
            }
            H::FnSet { .. } | H::RecordSet(_) | H::Builtin { op: B::Times | B::Seq, .. } if self.const_value(&set, &senv).is_none() => {
                let mark = self.frame.snapshot();
                let xl = self.expr(x, xenv, st);
                if let Some(m) = self.member_space_hir(xl, &set, &senv, st, depth) {
                    return Some(m);
                }
                self.frame.restore(mark);
                None
            }
            H::Let { .. } | H::Builtin { op: B::DotDot | B::Cup | B::Cap | B::SetMinus, .. } if self.const_value(&set, &senv).is_none() => {
                let mark = self.frame.snapshot();
                let xl = self.expr(x, xenv, st);
                if let Some(m) = self.member_decomposed_lowered(xl, &set, &senv, st) {
                    return Some(m);
                }
                self.frame.restore(mark);
                None
            }
            H::If { cond, then, els } => {
                // x \in (IF c THEN A ELSE B): membership in the chosen set.
                let xl = self.expr(x, xenv, st);
                if xl.ty == Ty::Val {
                    return None;
                }
                let t = self.temp(xl.ty);
                let tx = temp_ref(xl.ty, t);
                let c = self.bool_expr(cond, &senv, st);
                let (a, b) = self.with_guarded_branch(true, |this| {
                    let a = to_bool(this.member_of(tx.clone(), then, &senv, st));
                    let b = to_bool(this.member_of(tx, els, &senv, st));
                    (a, b)
                });
                Some(let_in([(t, xl)], Expr::new(Ty::Bool, ExprKind::If(c, a, b))))
            }
            H::SetFilter { bound, pred } => {
                // x \in {y \in S : P} <=> x \in S /\ P[y := x] (in that order),
                // unconditionally when `S` is non-reducible (`SetPredValue`),
                // or over a reducible `S` only when `-maxSetSize` holds, `x`
                // compares without error against `S`'s elements, and `P` is
                // pure, string-creation-free, and provably total over `S`.
                if !binders::single_binder(bound) {
                    return None;
                }
                let mark = self.frame.snapshot();
                let xl = self.expr(x, xenv, st);
                if self.expr_unwind || xl.ty == Ty::Val {
                    self.frame.restore(mark);
                    return None;
                }
                let t = self.temp(xl.ty);
                let tx = temp_ref(xl.ty, t);
                let base = self.expr(&bound.set, &senv, st);
                if self.expr_unwind {
                    self.frame.restore(mark);
                    return None;
                }
                let lazy_base = self.is_lazy_filter_base(&bound.set, &base, &senv);
                if !lazy_base
                    && (self.iter_bound(&base).is_none_or(|n| n as i64 > tlx_value::limits::growth_limit())
                        || self.volatile_expr(pred, &senv)
                        || self.expr_makes_strings(pred, &senv)
                        || !self.filter_pred_total_over(&xl, &base, &bound.vars, pred, &senv, st))
                {
                    self.frame.restore(mark);
                    return None;
                }
                let in_base = self.member_lowered(tx.clone(), None, base, &senv, st);
                let Some((penv, check)) = self.bind_elem(&bound.vars, &tx, &senv) else {
                    self.frame.restore(mark);
                    return None;
                };
                let p = binders::checked(check, self.with_guarded_branch(true, |this| this.bool_expr(pred, &penv, st)));
                if self.expr_unwind {
                    self.frame.restore(mark);
                    return None;
                }
                Some(let_in([(t, xl)], and(vec![to_bool(in_base), p])))
            }
            H::SetMap { expr: f, bounds } => {
                let [b] = &bounds[..] else { return None };
                if !binders::single_binder(b) {
                    return None;
                }
                self.try_speculative(|this| {
                    let s = this.expr(&b.set, &senv, st);
                    // A sequence domain is a runtime integer interval, not an
                    // encoded set. Count matching images without materializing
                    // the mapped tuples. Unlike EXISTS, a sum evaluates every
                    // image, retaining errors after an earlier match.
                    if !matches!(this.shape_of(s.ty), Some(Shape::Set { .. })) {
                        let (source, ety) = this.typed_iter(s);
                        let bound = this.iter_bound(&source)?;
                        // TLC's set former appends once per iteration before
                        // deduplication: answer membership directly only when the
                        // domain cannot exceed `-maxSetSize`.
                        if !matches!(&*source.kind, ExprKind::IntRange(..)) || bound > tlx_value::limits::growth_limit() as usize {
                            return None;
                        }
                        let t = this.iter_temp(ety, &source);
                        let (menv, check) = this.bind_elem(&b.vars, &temp_ref(ety, t), &senv)?;
                        // Building the mapped set also compares its images with
                        // each other. A query (e.g. an untyped model value) can
                        // compare with every image even when the images cannot
                        // be sorted together. Keep that normalization error.
                        if !this.mapped_images_comparable(f, &menv, st) {
                            return None;
                        }
                        let (mut binds, eq) = this.eq_after_eval(x, xenv, f, &menv, st);
                        let pred = binders::checked(check, to_bool(eq));
                        let body = Expr::new(Ty::Int, ExprKind::If(pred, int_lit(1), int_lit(0)));
                        let count = Expr::new(Ty::Int, ExprKind::Fold { product: false, bind: t, set: source, body });
                        binds.reverse();
                        return Some(let_in(binds, Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, count, int_lit(0)))));
                    }
                    if this.iter_bound(&s).is_none_or(|n| n as i64 > tlx_value::limits::growth_limit()) {
                        return None;
                    }
                    let Some(Shape::Set { elem, .. }) = this.shape_of(s.ty).cloned() else { unreachable!() };
                    if is_composite_bitset_elem(&elem) {
                        return None;
                    }
                    let s = this.strip_set_witness(s);
                    let sty = s.ty;
                    let esid = this.sid(&elem);
                    let t = this.temp(Ty::Enc(esid));
                    let (menv, check) = this.bind_elem(&b.vars, &temp_ref(Ty::Enc(esid), t), &senv)?;
                    if !this.mapped_images_comparable(f, &menv, st) {
                        return None;
                    }
                    // TLC evaluates `x` before it builds `{f : y \in S}`, so an
                    // erroring `x` is reported even when S has no element to
                    // compare with: the filter never runs the equality.
                    let (mut binds, eq) = this.eq_after_eval(x, xenv, f, &menv, st);
                    let pred = binders::checked(check, to_bool(eq));
                    let filtered = Expr::new(sty, ExprKind::Filter { bind: t, set: s, pred });
                    binds.reverse();
                    Some(let_in(binds, this.nonempty(filtered)?))
                })
            }
            _ => None,
        }
    }

    /// Whether `{y \in base_hir : P}` is guaranteed to stay a lazy
    /// `SetPredValue` in TLC (i.e. `base` is unconditionally non-`Reducible`).
    fn is_lazy_filter_base(&self, base_hir: &hir::Expr, base: &Expr, senv: &LEnv) -> bool {
        self.is_non_reducible_set_space(base_hir, senv)
            || matches!(&*base.kind, ExprKind::Subsets { .. })
            || matches!(
                &*base.kind,
                ExprKind::ValOp { op: op @ (B::Subset | B::Times | B::Seq), .. } if !self.ip.is_builtin_overridden(*op)
            )
            || matches!(&*base.kind, ExprKind::Const(v) if v.is_set() && !tlx_value::ops::is_reducible(v))
    }

    /// Whether `x \in {y \in base : pred}` over a reducible `base` can safely
    /// rewrite to `x \in base /\ pred[y := x]`: `x` must compare without error
    /// against `base`'s elements (so an empty filtered set cannot hide a
    /// comparability error), and `pred` must be provably total (error-free and
    /// boolean-valued) on every element of `base`.
    fn filter_pred_total_over(&mut self, xl: &Expr, base: &Expr, vars: &BoundVars, pred: &hir::Expr, senv: &LEnv, st: &St) -> bool {
        if self.probing_totality {
            return false;
        }
        let Some(xs) = self.value_shape_of(xl) else {
            return false;
        };
        let probe_mark = self.frame.snapshot();
        let prev_unwind = self.expr_unwind;
        let ok = self.with_totality_probe(|this| {
            let (source, ety, validated_const_interval) = match &*base.kind {
                // Constant intervals larger than `MAX_CONST_ELEMS` still have
                // exact integer bounds as an `IntRange`, avoiding unnecessary
                // materialization of total filters over e.g. `1..10000` or
                // large-offset windows like `1700000000..1700086399`.
                ExprKind::Const(Value::Interval(lo, hi)) if lo <= hi => {
                    (Expr::new(Ty::Val, ExprKind::IntRange(int_lit(*lo), int_lit(*hi))), Ty::Int, true)
                }
                _ => {
                    let (source, ety) = this.typed_iter_in(base.clone(), true);
                    (source, ety, false)
                }
            };
            if ety == Ty::Val {
                return false;
            }
            let probe_t = this.iter_temp(ety, &source);
            let probe_ref = temp_ref(ety, probe_t);
            let Some(elem_shape) = this.value_shape_of(&probe_ref) else {
                return false;
            };
            if !typed::shapes_comparable(&xs, &elem_shape) {
                return false;
            }
            let Some((probe_env, probe_check)) = this.bind_elem(vars, &probe_ref, senv) else {
                return false;
            };
            let probe_p = binders::checked(probe_check, this.bool_expr(pred, &probe_env, st));
            if this.expr_unwind {
                return false;
            }
            let forall = Expr::new(Ty::Bool, ExprKind::Forall { bind: probe_t, set: source, body: probe_p });
            if this.total_filter_predicate(&forall) {
                return true;
            }
            // A validated constant `Value::Interval(lo, hi)` cannot fail to
            // enumerate, even when its endpoints exceed `int_range_in`'s
            // magnitude cap (causing `total_iter_source` on `IntRange` to
            // decline). Re-check `probe_p` directly without seeded integer
            // bounds so pure comparisons stay O(1) while arithmetic remains
            // conservative.
            if validated_const_interval {
                if let ExprKind::Forall { body, .. } = &*forall.kind {
                    return this.total_filter_predicate(body);
                }
            }
            false
        });
        self.frame.restore(probe_mark);
        self.expr_unwind = prev_unwind;
        ok
    }

    /// Membership of a lowered `x` in `set`, structurally for composite set
    /// spaces, `LET`/intervals/set binary operations (`\cup`, `\cap`, `\`),
    /// else in the lowered set.
    pub(super) fn member_of(&mut self, x: Expr, set: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        self.member_of_at(x, set, env, st, 0)
    }

    pub(super) fn member_of_at(&mut self, x: Expr, set: &hir::Expr, env: &LEnv, st: &St, depth: usize) -> Expr {
        if depth <= 8 {
            if let Some((s, senv)) = self.peel_call(set, env) {
                match &*s.kind {
                    H::FnSet { .. } | H::RecordSet(_) | H::Builtin { op: B::Times | B::Seq | B::Subset, .. }
                        if x.ty != Ty::Val && self.const_value(&s, &senv).is_none() =>
                    {
                        if let Some(m) = self.member_space_hir(x.clone(), &s, &senv, st, depth) {
                            return m;
                        }
                    }
                    H::Let { .. } | H::Builtin { op: B::DotDot | B::Cup | B::Cap | B::SetMinus, .. }
                        if x.ty != Ty::Val && self.const_value(&s, &senv).is_none() =>
                    {
                        if let Some(m) = self.member_decomposed_lowered(x.clone(), &s, &senv, st) {
                            return m;
                        }
                    }
                    _ => {}
                }
            }
        }
        let s = self.extensional_set_expr(set, env, st);
        self.member_lowered(x, None, s, env, st)
    }

    /// Lower `xs \in lo..hi` with `lo` and `hi` already converted to `Ty::Int`,
    /// evaluating both bounds unconditionally (preserving TLC's interval bound
    /// type/evaluation errors).
    pub(super) fn member_dotdot_expr(&mut self, xs: &Expr, lo: Expr, hi: Expr) -> Option<Expr> {
        let untyped_mv = matches!(
            self.shape_of(xs.ty),
            Some(Shape::Atom(vs)) if vs.iter().all(|v| matches!(v, Value::ModelValue(m) if m.model_value_type().is_none()))
        );
        if untyped_mv {
            let (_, bl) = self.share(lo);
            let (_, bh) = self.share(hi);
            return Some(let_in(bh.into_iter().chain(bl), bool_lit(false)));
        }
        if matches!(self.shape_of(xs.ty), Some(Shape::Union(_))) {
            return None;
        }
        let xi = self.as_int(xs.clone()).ok()?;
        let (xi, bx) = self.share(xi);
        let (lo, bl) = self.share(lo);
        let (hi, bh) = self.share(hi);
        let member = and(vec![
            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, xi.clone(), lo)),
            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, xi, hi)),
        ]);
        Some(let_in(bh.into_iter().chain(bl).chain(bx), member))
    }

    /// Shape of a non-boxed expression `x`, if statically known.
    fn value_shape_of(&self, x: &Expr) -> Option<Shape> {
        match x.ty {
            Ty::Enc(_) => self.shape_of(x.ty).cloned(),
            Ty::Int => Some(Shape::Int { lo: i64::MIN, hi: i64::MAX }),
            Ty::Bool => Some(Shape::Bool),
            Ty::Val => match &*x.kind {
                ExprKind::Const(v) => Some(Shape::of(v)),
                _ => None,
            },
        }
    }

    /// Decompose `x \in set` over `LET`, dynamic intervals `lo..hi`, `\cup`,
    /// `\cap`, and `\` without materializing intermediate sets, preserving
    /// strict operand evaluation, comparability errors, and `-maxSetSize`.
    fn member_decomposed_lowered(&mut self, x: Expr, set: &hir::Expr, senv: &LEnv, st: &St) -> Option<Expr> {
        if x.ty == Ty::Val {
            return None;
        }
        let xs = self.value_shape_of(&x)?;
        let mark = self.frame.snapshot();
        let (tx, bind_x) = self.share(x);
        match self.decompose_set_member(&tx, &xs, set, senv, st, 0) {
            Some(plan) => Some(let_in(bind_x, plan.member)),
            None => {
                self.frame.restore(mark);
                None
            }
        }
    }

    /// Recursive extensional membership decomposition for validated reducible
    /// sets (`LET`, `lo..hi`, `\cup`, `\cap`, `\`, small `SetEnum`, constant
    /// sets/intervals, and encoded `Shape::Set`).
    fn decompose_set_member(
        &mut self,
        tx: &Expr,
        xs: &Shape,
        set: &hir::Expr,
        senv: &LEnv,
        st: &St,
        depth: usize,
    ) -> Option<SetMemberPlan> {
        if depth > 8 || self.volatile_expr(set, senv) {
            return None;
        }
        if self.const_value(set, senv).is_none() {
            let (p, penv) = self.peel_call(set, senv).unwrap_or_else(|| (set.clone(), senv.clone()));
            match &*p.kind {
                H::Let { defs, body } => {
                    let (env2, lets) = self.let_temps(defs, body, &penv, st, Some(expr::SetMode::SetExt));
                    let mut plan = self.decompose_set_member(tx, xs, body, &env2, st, depth + 1)?;
                    plan.member = let_in(lets.into_iter().rev(), plan.member);
                    return Some(plan);
                }
                H::Builtin { op: B::DotDot, args } if !self.ip.is_builtin_overridden(B::DotDot) && args.len() == 2 => {
                    let lo_raw = self.expr(&args[0], &penv, st);
                    let lo = self.as_int(lo_raw).ok()?;
                    let hi_raw = self.expr(&args[1], &penv, st);
                    let hi = self.as_int(hi_raw).ok()?;
                    let range = self.interval_range(&lo, &hi);
                    let max_card = range.and_then(|(a, b)| interval_span_of(a, b));
                    let elem = match range {
                        Some((a, b)) if a <= b => Shape::Int { lo: a, hi: b },
                        _ => Shape::Int { lo: i64::MIN, hi: i64::MAX },
                    };
                    if !typed::shapes_comparable(xs, &elem) {
                        return None;
                    }
                    let member = self.member_dotdot_expr(tx, lo, hi)?;
                    return Some(SetMemberPlan { member, max_card, elem });
                }
                H::Builtin { op: op @ (B::Cup | B::Cap | B::SetMinus), args } if !self.ip.is_builtin_overridden(*op) && args.len() == 2 => {
                    let pa = self.decompose_set_member(tx, xs, &args[0], &penv, st, depth + 1)?;
                    let pb = self.decompose_set_member(tx, xs, &args[1], &penv, st, depth + 1)?;
                    let raw_result = match op {
                        B::Cup => pa.max_card.zip(pb.max_card).and_then(|(na, nb)| na.checked_add(nb)),
                        B::Cap => pa.max_card.zip(pb.max_card).map(|(na, nb)| na.min(nb)),
                        B::SetMinus => pa.max_card,
                        _ => unreachable!(),
                    };
                    let max_card = checked_set_op_card(&[pa.max_card, pb.max_card], raw_result, None)?;
                    if !typed::shapes_comparable(&pa.elem, &pb.elem)
                        || !typed::shapes_comparable(&pa.elem, &pa.elem)
                        || !typed::shapes_comparable(&pb.elem, &pb.elem)
                        || !typed::shapes_comparable(xs, &pa.elem)
                        || !typed::shapes_comparable(xs, &pb.elem)
                    {
                        return None;
                    }
                    let ta = self.temp(Ty::Bool);
                    let tb = self.temp(Ty::Bool);
                    let combined = match op {
                        B::Cup => or(vec![temp_ref(Ty::Bool, ta), temp_ref(Ty::Bool, tb)]),
                        B::Cap => and(vec![temp_ref(Ty::Bool, ta), temp_ref(Ty::Bool, tb)]),
                        B::SetMinus => and(vec![temp_ref(Ty::Bool, ta), not(temp_ref(Ty::Bool, tb))]),
                        _ => unreachable!(),
                    };
                    let member = let_in([(tb, pb.member), (ta, pa.member)], combined);
                    let elem = match op {
                        B::Cup if pa.elem != pb.elem => pa.elem.join(&pb.elem),
                        _ => pa.elem,
                    };
                    return Some(SetMemberPlan { member, max_card: Some(max_card), elem });
                }
                H::SetEnum(es) if !es.is_empty() && es.len() <= 8 => {
                    let mut binds = Vec::new();
                    let mut parts = Vec::with_capacity(es.len());
                    let mut elem = Shape::Never;
                    for e in es {
                        let y = self.expr(e, &penv, st);
                        let ys = self.value_shape_of(&y)?;
                        if !typed::shapes_comparable(xs, &ys) || !typed::shapes_comparable(&ys, &ys) {
                            return None;
                        }
                        if elem != Shape::Never && !typed::shapes_comparable(&elem, &ys) {
                            return None;
                        }
                        elem = elem.join(&ys);
                        let (y, bind) = self.share(y);
                        binds.extend(bind);
                        let eq = to_bool(self.typed_eq(y, tx.clone()));
                        if has_boxed_member(&eq) {
                            return None;
                        }
                        parts.push(eq);
                    }
                    let member = let_in(binds.into_iter().rev(), or(parts));
                    return Some(SetMemberPlan { member, max_card: Some(es.len()), elem });
                }
                _ => {}
            }
        }
        let ls = self.expr(set, senv, st);
        if ls.ty == Ty::Val && !matches!(&*ls.kind, ExprKind::Const(Value::Set(_) | Value::Interval(..))) {
            return None;
        }
        let elem = self.set_elem_shape(&ls)?;
        if !typed::shapes_comparable(xs, &elem) || !typed::shapes_comparable(&elem, &elem) {
            return None;
        }
        let max_card = self.iter_bound(&ls);
        let member = to_bool(self.member_lowered(tx.clone(), None, ls, senv, st));
        if has_boxed_member(&member) {
            return None;
        }
        Some(SetMemberPlan { member, max_card, elem })
    }

    /// `a = b` for expressions in different environments, with `a` evaluated
    /// first: the returned bindings (in evaluation order) evaluate `a` (each
    /// component for literal tuples of the same length on both sides, as TLC
    /// evaluates both tuples), and the comparison uses their temps.
    fn eq_after_eval(&mut self, a: &hir::Expr, aenv: &LEnv, b: &hir::Expr, benv: &LEnv, st: &St) -> (Vec<(Temp, Expr)>, Expr) {
        if let (H::Tuple(xs), H::Tuple(ys)) = (&*a.kind, &*b.kind) {
            if xs.len() == ys.len() && !xs.is_empty() {
                let mut binds = Vec::new();
                let mut parts = Vec::new();
                for (x, y) in xs.iter().zip(ys) {
                    let (bs, p) = self.eq_after_eval(x, aenv, y, benv, st);
                    binds.extend(bs);
                    parts.push(to_bool(p));
                }
                return (binds, self.strict_and(parts));
            }
        }
        let x = self.expr(a, aenv, st);
        let (tx, bind) = self.share(x);
        let y = self.with_guarded_branch(true, |this| this.expr_as(b, tx.ty, benv, st));
        (bind.into_iter().collect(), self.typed_eq(tx, y))
    }

    /// Images of a mapped sequence domain can be normalized without a
    /// cross-element type error. Tuple images are commonly constructed
    /// without an encoding (log index/term pairs), so inspect their fields.
    /// Runs as a rollback-only type probe so no temps or materialized
    /// definitions leak into the caller's frame.
    fn mapped_images_comparable(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> bool {
        if let H::Tuple(parts) = &*e.kind {
            return parts.iter().all(|p| self.mapped_images_comparable(p, env, st));
        }
        let mut ok = false;
        let _ = self.try_speculative(|this| {
            let x = this.with_guarded_branch(true, |this| this.expr(e, env, st));
            if !this.expr_unwind {
                ok = match x.ty {
                    Ty::Int | Ty::Bool => true,
                    Ty::Enc(sid) => typed::shapes_comparable(this.typing.shape(sid), this.typing.shape(sid)),
                    Ty::Val => false,
                };
            }
            None::<()>
        });
        ok
    }

    /// Membership of an unboxed integer in a constant set.
    fn member_const_int(&self, x: &Expr, set: &Value) -> Option<Expr> {
        match set {
            Value::Interval(lo, hi) => Some(and(vec![
                Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, x.clone(), int_lit(*lo))),
                Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, x.clone(), int_lit(*hi))),
            ])),
            Value::LazySet(l) if matches!(**l, LazySet::Nat) => {
                Some(Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, x.clone(), int_lit(0))))
            }
            Value::LazySet(l) if matches!(**l, LazySet::Int) => Some(bool_lit(true)),
            // E.g. `Nat \ {0}` (TLC tests both operands).
            Value::LazySet(l) => match &**l {
                LazySet::Diff(a, b) => Some(and(vec![self.member_const_int(x, a)?, not(self.member_const_int(x, b)?)])),
                LazySet::Cap(a, b) => Some(and(vec![self.member_const_int(x, a)?, self.member_const_int(x, b)?])),
                LazySet::Cup(a, b) => Some(or(vec![self.member_const_int(x, a)?, self.member_const_int(x, b)?])),
                _ => None,
            },
            // A few integers: comparisons.
            Value::Set(es) if es.len() <= 16 && es.iter().all(|e| matches!(e, Value::Int(_))) => {
                Some(or_any(es.iter().map(|e| eq(x.clone(), const_expr(e.clone()))).collect()))
            }
            _ => None,
        }
    }

    /// Membership of an encoded value (shape `sid`) in a constant set,
    /// compiled structurally: function/record/product sets check each slot,
    /// intervals compare, enumerated sets of scalars test a rank bitmask,
    /// `SUBSET T` tests a mask. `None` if not applicable.
    fn member_const(&mut self, x: &Expr, sid: ShapeId, set: &Value, depth: usize) -> Option<Expr> {
        if depth > 8 {
            return None;
        }
        if matches!(self.typing.shape(sid), Shape::Dyn) && !matches!(set, Value::Set(es) if es.is_empty()) {
            let xi = Expr::new(Ty::Int, ExprKind::Convert(x.clone()));
            let mark = self.frame.snapshot();
            let (tx, bind) = self.share(xi);
            if let Some(m) = self.member_const_int(&tx, set) {
                return Some(let_in(bind, m));
            }
            self.frame.restore(mark);
        }
        // Structural tests and rank masks are cheaper than semantic tables.
        // In particular, total atom universes must retain their mask lowering.
        if let Some(m) = self.member_const_structural(x, sid, set, depth) {
            return Some(m);
        }
        let Shape::Atom(atoms) = self.typing.shape(sid) else { return None };
        if atoms.len() > 256 || set.enum_elements()?.len() > 256 {
            return None;
        }
        // Do not normalize a deferred enumeration: its element order decides
        // whether membership returns before a later incomparable element.
        let table = consts::with_const_fuel(|| {
            let mut out = Vec::with_capacity(atoms.len());
            for a in atoms.iter() {
                match tlx_value::ops::member(a, set) {
                    Ok(b) => out.push(i32::from(b)),
                    Err(_) if tlx_value::fuel::is_exhausted() => return None,
                    Err(_) => out.push(-1),
                }
            }
            Some(out)
        })?;
        Some(self.truth_error_table(x.clone(), table))
    }

    fn member_const_structural(&mut self, x: &Expr, sid: ShapeId, set: &Value, depth: usize) -> Option<Expr> {
        let shape = self.typing.shape(sid).clone();
        if let Shape::Union(arms) = &shape {
            if !matches!(set, Value::Set(_)) {
                return self.member_union_with(x, arms, |this, payload, asid| this.member_any(payload, asid, set, depth + 1));
            }
        }
        // An untyped model value is in no set of functions, records,
        // tuples, sequences or numbers (no error), e.g. the model-value arm
        // of a union in a set of records.
        if member_space::is_untyped_mv_only(&shape)
            && matches!(set, Value::LazySet(l) if matches!(**l, LazySet::FcnSet(..) | LazySet::RecordSet(_) | LazySet::Product(_) | LazySet::Seq(_) | LazySet::Nat | LazySet::Int | LazySet::StringSet))
        {
            return Some(bool_lit(false));
        }
        match set {
            Value::LazySet(l) => match &**l {
                LazySet::Enum(elems) => self.member_enum(x, sid, &shape, elems),
                LazySet::Union(outer) => {
                    // UNION {S1, S2, ...}: in some Si. Preserve outer-set
                    // normalization so incomparable outer members error as in
                    // `tlx_value::ops::for_each_element`.
                    let inner = consts::with_const_fuel(|| tlx_value::ops::enumerate_normalized(outer)).ok()?;
                    if inner.len() > 64 {
                        return None;
                    }
                    let parts = inner.iter().map(|s| self.member_any(x, sid, s, depth + 1)).collect::<Option<Vec<_>>>()?;
                    Some(or_any(parts.into_iter().filter(|p| !is_false(p)).collect()))
                }
                LazySet::Seq(t) => self.member_seq_with(x, &shape, |this, slot, ssid| this.member_any(&slot, ssid, t, depth + 1)),
                LazySet::FcnSet(dom, range) if matches!(shape, Shape::Map { .. }) => self.map_in_fcn_set(x, &shape, dom, range, depth),
                LazySet::FcnSet(dom, range) => {
                    self.member_fn_set_fixed_with(x, &shape, &member_space::FnSpaceDomain::Const(dom), |this, slot, ssid| {
                        this.member_any(&slot, ssid, range, depth + 1)
                    })
                }
                LazySet::RecordSet(fields) => {
                    self.member_record_set_with(x, &shape, fields, |this, slot, ssid, fset| this.member_any(&slot, ssid, fset, depth + 1))
                }
                LazySet::Product(sets) => {
                    self.member_product_with(x, &shape, sets, |this, slot, ssid, s| this.member_any(&slot, ssid, s, depth + 1))
                }
                LazySet::Subset(t) => self.member_subset(x, &shape, t, depth),
                LazySet::Nat | LazySet::Int => {
                    let xi = self.as_int(x.clone()).ok()?;
                    self.member_const_int(&xi, set)
                }
                LazySet::Cup(a, b) => {
                    // (A chain of unions does not count as nesting: it is as deep as
                    // the set value, which is finite.)
                    let (p, q) = (self.member_any(x, sid, a, depth)?, self.member_any(x, sid, b, depth)?);
                    Some(match (is_false(&p), is_false(&q)) {
                        (true, _) => q,
                        (_, true) => p,
                        _ => or(vec![p, q]),
                    })
                }
                LazySet::Cap(a, b) => {
                    let (p, q) = (self.member_any(x, sid, a, depth + 1)?, self.member_any(x, sid, b, depth + 1)?);
                    Some(and_all(vec![p, q]))
                }
                LazySet::Diff(a, b) => {
                    let (p, q) = (self.member_any(x, sid, a, depth + 1)?, self.member_any(x, sid, b, depth + 1)?);
                    Some(and_all(vec![p, not(q)]))
                }
                LazySet::StringSet => match &shape {
                    Shape::Atom(u) if u.iter().all(|a| matches!(a, Value::Str(_))) => Some(bool_lit(true)),
                    _ => None,
                },
                _ => None,
            },
            // Untyped model values are in no interval (no error).
            Value::Interval(..) if member_space::is_untyped_mv_only(&shape) => Some(bool_lit(false)),
            Value::Interval(..) => {
                let xi = self.as_int(x.clone()).ok()?;
                self.member_const_int(&xi, set)
            }
            Value::Set(elems) => self.member_enum(x, sid, &shape, elems),
            _ => None,
        }
    }

    /// `member_const` for a slot of any scalar/encoded type.
    pub(super) fn member_any(&mut self, x: &Expr, sid: ShapeId, set: &Value, depth: usize) -> Option<Expr> {
        if let Some(Shape::Int { .. }) = self.shape_of(Ty::Enc(sid)) {
            if let Ok(xi) = self.as_int(x.clone()) {
                if let Some(m) = self.member_const_int(&xi, set) {
                    return Some(m);
                }
            }
        }
        self.member_const(x, sid, set, depth)
    }

    /// Slots of an encoded function/tuple/record, as (key, location, slot shape).
    pub(super) fn slots(&mut self, shape: &Shape) -> Option<Vec<(Value, FieldLoc, Shape)>> {
        let fl = FieldLayout::of_shape(shape)?;
        let mut out = Vec::with_capacity(fl.locs.len());
        match shape {
            Shape::Fcn { dom, range, .. } => {
                self.sid(range);
                for (d, &loc) in dom.iter().zip(fl.locs.iter()) {
                    out.push((d.clone(), loc, (**range).clone()));
                }
            }
            Shape::Tuple(es) => {
                for (i, (e, &loc)) in es.iter().zip(fl.locs.iter()).enumerate() {
                    self.sid(e);
                    out.push((Value::Int(i as i64 + 1), loc, e.clone()));
                }
            }
            Shape::Record(fs) => {
                for ((n, f), &loc) in fs.iter().zip(fl.locs.iter()) {
                    self.sid(f);
                    out.push((Value::Str(*n), loc, f.clone()));
                }
            }
            _ => return None,
        }
        Some(out)
    }

    /// `x \in SUBSET t` for a bitset `x`: no element outside `t`'s mask.
    pub(super) fn member_subset(&mut self, x: &Expr, shape: &Shape, t: &Value, depth: usize) -> Option<Expr> {
        let Shape::Set { elem, .. } = shape else { return None };
        let Some(n) = bitset_universe(elem) else {
            // Not a bitset: every element is in `t`.
            let (src, ety) = self.typed_iter_in(x.clone(), true);
            let Ty::Enc(esid) = ety else { return None };
            if !src.is_typed_source() {
                return None;
            }
            let e = self.temp(ety);
            let m = self.member_any(&temp_ref(ety, e), esid, t, depth + 1)?;
            return Some(Expr::new(Ty::Bool, ExprKind::Forall { bind: e, set: src, body: m }));
        };
        if n == 0 {
            return Some(bool_lit(true));
        }
        let x = self.strip_set_witness(x.clone());
        let Ty::Enc(esid) = x.ty else { return None };
        let mut mask = vec![0u64; self.words(esid) as usize];
        let elem_node = tlx_layout::LayoutNode::new(elem);
        for r in 0..n {
            let v = elem_node.unrank(r);
            if consts::with_const_fuel(|| tlx_value::ops::member(&v, t)).ok()? {
                set_bit(&mut mask, r);
            }
        }
        let m = Expr::new(Ty::Enc(esid), ExprKind::ConstWords(mask.into()));
        let outside = Expr::new(Ty::Enc(esid), ExprKind::BitSetOp(SetOp::Diff, x, m));
        Some(eq(outside, self.zero_enc(esid)))
    }

    /// `x \in {e1, ..., en}`: a rank bitmask for scalars, comparisons with
    /// the encodings of a few composite elements.
    fn member_enum(&mut self, x: &Expr, sid: ShapeId, shape: &Shape, elems: &[Value]) -> Option<Expr> {
        // Elements outside the shape count as unequal: only if comparing
        // them with `x` is no TLC error.
        if !typed::eq_comparable(shape, elems) {
            return None;
        }
        if shape.is_scalar() {
            let n = shape.cardinality()?;
            if n > 1 << 16 {
                return None;
            }
            let node = self.typing.node(sid);
            let mut mask = vec![0u64; n.div_ceil(64).max(1) as usize];
            for e in elems {
                if let Ok(r) = node.rank(e) {
                    set_bit(&mut mask, r);
                }
            }
            let ssid =
                self.sid(&Shape::Set { elem: Box::new(shape.clone()), max_card: n as usize, witness: tlx_layout::SetWitness::Enumerated });
            if self.words(ssid) as usize != mask.len() {
                return None;
            }
            let m = Expr::new(Ty::Enc(ssid), ExprKind::ConstWords(mask.into()));
            return Some(Expr::new(Ty::Bool, ExprKind::BitMember { set: m, rank: Expr::new(Ty::Int, ExprKind::Rank(x.clone())) }));
        }
        if elems.len() <= 16 {
            let consts: Vec<Expr> = elems.iter().filter_map(|e| self.const_words_semantic(e, sid)).collect();
            let parts = consts.into_iter().map(|c| self.typed_eq(x.clone(), c)).collect();
            return Some(or_any(parts));
        }
        if shape.has_dynamic_witness() || tlx_layout::layout::has_ref(shape) {
            return None;
        }
        // Many composite elements: binary search in a constant sorted array
        // of their encodings (elements that do not fit `shape` are never
        // equal to `x`).
        let ew = self.words(sid) as usize;
        let node = self.typing.node(sid);
        let mut encs: Vec<Vec<u64>> = elems
            .iter()
            .filter_map(|e| {
                let mut w = vec![0u64; ew];
                node.encode_semantic(&e.normalize().ok()?, &mut w).ok().map(|_| w)
            })
            .collect();
        encs.sort();
        encs.dedup();
        // A plain word array (the shape only gives its size: a set shape
        // over a small universe would be a bitset).
        let n = encs.len();
        let ssid = self.sid(&Shape::Seq { elem: Box::new(Shape::Int { lo: i64::MIN, hi: i64::MAX }), max_len: (n * ew).max(1) });
        let mut words = vec![n as u64];
        words.extend(encs.into_iter().flatten());
        words.resize(self.words(ssid) as usize, 0);
        let set = Expr::new(Ty::Enc(ssid), ExprKind::ConstWords(words.into()));
        Some(Expr::new(Ty::Bool, ExprKind::SortedMember { set, elem: x.clone(), elem_words: ew as u32 }))
    }
}

/// Result of decomposing `tx \in S` for a validated reducible set `S`.
struct SetMemberPlan {
    member: Expr,
    max_card: Option<usize>,
    elem: Shape,
}

/// Whether `e` still relies on a boxed `ValOp` membership/interval, boxed
/// equality, or an interpreter fallback (`Interp`).
pub(super) fn has_boxed_member(e: &Expr) -> bool {
    let mut found = match &*e.kind {
        ExprKind::Interp { .. } | ExprKind::ValOp { op: B::In | B::DotDot, .. } => true,
        ExprKind::Eq(a, _) => a.ty == Ty::Val,
        _ => false,
    };
    if !found {
        e.for_each_child(&mut |c| found |= has_boxed_member(c));
    }
    found
}

fn set_bit(mask: &mut [u64], r: u64) {
    mask[(r / 64) as usize] |= 1 << (r % 64);
}

/// A constant, variable or temp, or a fixed slice of one.
pub(super) fn is_slice_path(x: &Expr) -> bool {
    match &*x.kind {
        ExprKind::Slice { base, .. } => is_slice_path(base),
        ExprKind::Const(_) | ExprKind::ConstWords(_) | ExprKind::Var(_) | ExprKind::NextVar(_) | ExprKind::Temp(_) => true,
        _ => false,
    }
}
