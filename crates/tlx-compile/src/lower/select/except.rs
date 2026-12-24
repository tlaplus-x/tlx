//! `EXCEPT` lowering on encoded values (`[b EXCEPT !k1!...!kn = val, ...]`).
//!
//! Each update evaluates `b` and every key in its path eagerly once in
//! left-to-right path order (matching `tlx-eval::except`), then updates
//! conditionally so the replacement `val` is guarded by domain membership.

use tlx_sema::hir::{self, ExprKind as H};
use tlx_value::Value;

use super::{lookup_const_key, product_columns, ConstKeyLookup, Sel};
use crate::lower::*;

/// One key step of an `EXCEPT` path lowered eagerly up front (once per update,
/// in path order) to match TLC / `tlx-eval::except` key-evaluation semantics.
pub(in crate::lower) enum LoweredExceptKey {
    Single(Expr),
    Product(Vec<Expr>),
}

/// Pure, infallible atomic IR node that needs no temp binding for eager once-only
/// evaluation (unlike `is_trivial`, excludes `ValOp(DotDot)` and conversions).
fn is_pure_atomic(x: &Expr) -> bool {
    matches!(&*x.kind, ExprKind::Const(_) | ExprKind::ConstWords(_) | ExprKind::Var(_) | ExprKind::NextVar(_) | ExprKind::Temp(_))
}

/// Expected element/field shape reached after stepping through `key` on `shape`
/// (used only to guide eager key lowering for deeper `EXCEPT` steps).
fn except_inner_shape(shape: &Shape, key: &LoweredExceptKey) -> Option<Shape> {
    match shape {
        Shape::Seq { elem, .. } => Some((**elem).clone()),
        Shape::Map { range, .. } | Shape::Fcn { range, .. } => Some((**range).clone()),
        Shape::Record(fs) => match key {
            LoweredExceptKey::Single(k) => match &*k.kind {
                ExprKind::Const(Value::Str(s)) => fs.iter().find(|(n, _)| n == s).map(|(_, sh)| sh.clone()),
                _ => fs.first().filter(|(_, f)| fs.iter().all(|(_, g)| g == f)).map(|(_, f)| f.clone()),
            },
            LoweredExceptKey::Product(_) => None,
        },
        Shape::Tuple(es) => match key {
            LoweredExceptKey::Single(k) => match &*k.kind {
                ExprKind::Const(Value::Int(i)) if *i >= 1 && (*i as usize) <= es.len() => Some(es[*i as usize - 1].clone()),
                _ => es.first().filter(|e| es.iter().all(|g| g == *e)).cloned(),
            },
            LoweredExceptKey::Product(_) => None,
        },
        _ => None,
    }
}

impl Lowerer<'_> {
    /// `[b EXCEPT ![k1]... = v1, ...]` on an encoded `b`: updates apply in
    /// order; a path `![a][b]` updates `@[a]` with `[@[a] EXCEPT ![b] = ...]`.
    pub(in crate::lower) fn typed_except(
        &mut self,
        base: &hir::Expr,
        updates: &[(Vec<hir::ExceptKey>, hir::Expr)],
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        self.try_speculative(|this| {
            let mut cur = this.expr(base, env, st);
            if this.is_ref(cur.ty) {
                let Ty::Enc(rsid) = cur.ty else { unreachable!() };
                if !updates.iter().all(|(_, val)| this.preserves_lazy_into(val, env, this.typing.shape(rsid), st)) {
                    return None;
                }
                return Some(this.ref_except(cur, updates, env, st));
            }
            if !matches!(cur.ty, Ty::Enc(_)) {
                return None;
            }
            for (i, (keys, val)) in updates.iter().enumerate() {
                cur = this.with_guarded_branch(i > 0, |this| this.except_update(cur, keys, val, env, st))?;
            }
            Some(cur)
        })
    }

    /// Share `x` into a temp unless it is a pure atomic node (`Const`, `Var`,
    /// `NextVar`, `Temp`, `ConstWords`) that cannot fail or reorder effects.
    fn share_eager(&mut self, x: Expr) -> (Expr, Option<(Temp, Expr)>) {
        if is_pure_atomic(&x) {
            return (x, None);
        }
        let t = self.temp(x.ty);
        self.note_temp(t, &x);
        (temp_ref(x.ty, t), Some((t, x)))
    }

    /// Lower one `EXCEPT` update `[b EXCEPT !k1!...!kn = val]` by evaluating
    /// `b` and every key `k1..=kn` eagerly once in path order (matching
    /// `tlx-eval::except`), then applying the conditional path update so only
    /// `val` is guarded by domain membership.
    pub(in crate::lower) fn except_update(
        &mut self,
        b: Expr,
        keys: &[hir::ExceptKey],
        val: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let mut binds: Vec<(Temp, Expr)> = Vec::new();
        let (b, bind_b) = self.share_eager(b);
        binds.extend(bind_b);
        let mut cur_shape = self.shape_of(b.ty).cloned();
        let mut lowered = Vec::with_capacity(keys.len());
        for k in keys {
            let lk = match k {
                hir::ExceptKey::Field(f) => LoweredExceptKey::Single(val_lit(Value::str(f))),
                hir::ExceptKey::Index(ix) if ix.len() == 1 => {
                    let peeled_product = cur_shape.as_ref().and_then(|s| match s {
                        Shape::Fcn { dom, .. } => {
                            let (t, tenv) = self.peel(&ix[0], env)?;
                            let H::Tuple(es) = &*t.kind else { return None };
                            let cols = product_columns(dom, es.len())?;
                            if cols.iter().any(|c| matches!(c.first(), Some(Value::Bool(_)))) {
                                return None;
                            }
                            Some((es.clone(), tenv))
                        }
                        _ => None,
                    });
                    if let Some((es, tenv)) = peeled_product {
                        let mut comps = Vec::with_capacity(es.len());
                        for e in &es {
                            let c = self.expr(e, &tenv, st);
                            let (c, bc) = self.share_eager(c);
                            binds.extend(bc);
                            comps.push(c);
                        }
                        LoweredExceptKey::Product(comps)
                    } else {
                        let sorted_key = cur_shape.as_ref().and_then(|s| {
                            matches!(s, Shape::Map { .. }).then(|| {
                                let sid = self.sid(s);
                                self.sorted_map_info(Ty::Enc(sid)).map(|(k, _, _, _, _)| k)
                            })?
                        });
                        let expr = if let Some(key_shape) = sorted_key {
                            if self.constructs(&ix[0], env) {
                                let ksid = self.sid(&key_shape);
                                self.expr_into(&ix[0], env, st, ksid)
                            } else {
                                self.expr(&ix[0], env, st)
                            }
                        } else {
                            self.expr(&ix[0], env, st)
                        };
                        let (expr, bk) = self.share_eager(expr);
                        binds.extend(bk);
                        LoweredExceptKey::Single(expr)
                    }
                }
                hir::ExceptKey::Index(ix) => {
                    let mut comps = Vec::with_capacity(ix.len());
                    for a in ix {
                        let c = self.expr(a, env, st);
                        let (c, bc) = self.share_eager(c);
                        binds.extend(bc);
                        comps.push(c);
                    }
                    LoweredExceptKey::Product(comps)
                }
            };
            cur_shape = cur_shape.as_ref().and_then(|s| except_inner_shape(s, &lk));
            lowered.push(lk);
        }
        if self.expr_unwind {
            return None;
        }
        let updated = self.except_path(b, &lowered, val, env, st)?;
        Some(let_in(binds.into_iter().rev(), updated))
    }

    /// `[b EXCEPT !k1!k2... = val]` on an encoded `b` with all keys already
    /// lowered eagerly by `except_update` (the result has `b`'s encoding).
    /// `@` in `val` is the old value at the full path.
    pub(in crate::lower) fn except_path(
        &mut self,
        b: Expr,
        keys: &[LoweredExceptKey],
        val: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let Ty::Enc(bsid) = b.ty else { return None };
        let Some((first, rest)) = keys.split_first() else {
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
        };
        let (b, bind_b) = self.share(b);
        let key = match first {
            LoweredExceptKey::Product(comps) => return self.except_product(b, bind_b, comps.clone(), rest, val, env, st),
            LoweredExceptKey::Single(k) => k.clone(),
        };
        let x = if self.map_parts(b.ty).is_some() {
            self.map_except(b, key, rest, val, env, st)?
        } else if self.sorted_map_info(b.ty).is_some() {
            self.sorted_map_except(b, key, rest, val, env, st)?
        } else if let Some(Shape::Seq { elem, max_len }) = self.shape_of(b.ty).cloned() {
            self.seq_except(b, key, &elem, max_len, rest, val, env, st)?
        } else {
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
            // A union of function-like arms: the arm's tag selects the one to update.
            if matches!(self.shape_of(b.ty), Some(Shape::Union(_))) {
                self.except_union(b, key, rest, val, env, st)?
            } else {
                self.except_at(b, key, rest, val, env, st)?
            }
        };
        Some(let_in(bind_b, x))
    }

    /// `[b EXCEPT ![k1]... = val]` on an encoded `b` with its first key
    /// `key` already lowered (the caller shares `b`). `@` in `val` is the
    /// old value at the slot `key` selects.
    fn except_at(&mut self, b: Expr, key: Expr, rest: &[LoweredExceptKey], val: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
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
        let conditional = !matches!(sel, Sel::Loc(_));
        let v = self.with_guarded_branch(conditional, |this| this.except_path(old, rest, val, env, st))?;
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
        let pos = if arm_positions.is_empty() {
            int_lit(-1)
        } else {
            self.union_tag_if(key.clone(), arms.len(), Ty::Int, int_lit(-1), arm_positions.into_iter())
        };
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
    fn except_union(&mut self, b: Expr, key: Expr, rest: &[LoweredExceptKey], val: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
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
            let r = self.with_guarded_branch(true, |this| this.except_at(payload, key.clone(), rest, val, env, st))?;
            // Arm index, then the arm's encoding padded to the widest arm.
            parts.push((i, self.union_arm_coerce(&r, bsid)?));
        }
        let default = Expr::new(Ty::Enc(bsid), ExprKind::Fail("EXCEPT applied to a value that is not a function".into()));
        let x = self.union_tag_if(b, arms.len(), Ty::Enc(bsid), default, parts.into_iter());
        Some(let_in(bind_k, x))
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
        rest: &[LoweredExceptKey],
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
        let v = self.with_guarded_branch(true, |this| this.except_path(old, rest, val, env, st))?;
        let lsid = self.sid(&Shape::Int { lo: 0, hi: max_len as i64 });
        let ssid = self.sid(&Shape::Tuple(vec![elem.clone(); max_len].into()));
        let len_word = Expr::new(Ty::Enc(lsid), ExprKind::Slice { base: b.clone(), loc: FieldLoc::Words(0) });
        let tup_slot = SlotLayout::of_fixed(elem, max_len);
        let (loc, upd_slot, packed) = match tup_slot {
            SlotLayout::Bits { top, .. } if top < 64 => (FieldLoc::Bits(BitPos::new(1, 64 - top, top)), tup_slot, true),
            SlotLayout::Words(_) | SlotLayout::Bits { .. } => (FieldLoc::Words(1), slot, false),
        };
        let slots = Expr::new(Ty::Enc(ssid), ExprKind::Slice { base: b.clone(), loc });
        let upd = Expr::new(
            Ty::Enc(ssid),
            ExprKind::ExceptIndex {
                base: slots,
                arg: i.clone(),
                map: IndexMap::IntRange { lo: 1, n: max_len as u32 },
                slot: upd_slot,
                value: v,
            },
        );
        let new = if packed {
            Expr::new(Ty::Enc(bsid), ExprKind::Pack { locs: vec![FieldLoc::Words(0), loc].into(), parts: vec![len_word, upd] })
        } else {
            Expr::new(Ty::Enc(bsid), ExprKind::Concat(vec![len_word, upd]))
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
        rest: &[LoweredExceptKey],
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
        let v = self.with_guarded_branch(true, |this| this.except_path(old, rest, val, env, st))?;
        let upd = Expr::new(Ty::Enc(bsid), ExprKind::ExceptIndex { base: b.clone(), arg: pos, map, slot, value: v });
        // TLC: EXCEPT on a key outside the domain leaves the function unchanged.
        let x = Expr::new(Ty::Enc(bsid), ExprKind::If(valid, upd, b));
        Some(let_in(bind_p.into_iter().chain(binds).chain(bind_b), x))
    }
}
