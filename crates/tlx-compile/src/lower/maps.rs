//! Encoded maps (`Shape::Map`): functions whose domain varies over subsets
//! of a finite key universe (bags, functions on `0..n` with a variable `n`).
//! A map is a presence bitset over the key universe followed by one range
//! slot per key (see `types::map_dims`), or a sorted key-value array when the
//! key universe is too large for a bitset (`types::sorted_map_dims`).
//!
//! Here: `DOMAIN m`, application, `EXCEPT`, construction `[x \in S |-> e]`
//! over a computed domain, `k :> v`, `f @@ g`, membership in `[D -> R]`, and
//! coercions from other function encodings.

use tlx_layout::FcnWitness;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, ExprKind as H};
use tlx_value::plan::Absent;
use tlx_value::Value;

use super::*;
use crate::types::{map_dims, map_domain_shape, sorted_map_dims, sorted_map_domain_shape};

/// Most entries of a fixed-domain function converted entry by entry.
const MAX_COERCED_ENTRIES: usize = 64;

/// Witness word to store when constructing or coercing a map of witness
/// `dst_w` from a domain or map of witness `src_w` (`None` when incompatible).
fn map_witness_word(dst_w: FcnWitness, src_w: FcnWitness) -> Option<Option<u64>> {
    use FcnWitness as W;
    match (dst_w, src_w) {
        (W::Enumerated, W::Enumerated) | (W::Interval, W::Interval) => Some(None),
        (W::Dynamic, W::Enumerated) => Some(Some(1)),
        (W::Dynamic, W::Interval) => Some(Some(0)),
        _ => None,
    }
}

/// Witness word to store when coercing a fixed-domain function, tuple, or
/// record `src` into a map of witness `dst_w` (`None` when incompatible).
fn fixed_to_map_witness(src: &Shape, dst_w: FcnWitness) -> Option<Option<u64>> {
    use FcnWitness as W;
    match (src, dst_w) {
        (Shape::Tuple(_), W::Interval) => Some(None),
        (Shape::Tuple(_) | Shape::Record(_), W::Dynamic) => Some(Some(0)),
        (Shape::Fcn { witness: W::Enumerated, key_variants, .. }, W::Enumerated) if key_variants.is_empty() => Some(None),
        (Shape::Fcn { witness: W::Interval, key_variants, .. }, W::Interval) if key_variants.is_empty() => Some(None),
        (Shape::Fcn { witness: W::Enumerated, key_variants, .. }, W::Dynamic) if key_variants.is_empty() => Some(Some(1)),
        (Shape::Fcn { witness: W::Interval, key_variants, .. }, W::Dynamic) if key_variants.is_empty() => Some(Some(0)),
        _ => None,
    }
}

impl Lowerer<'_> {
    /// Key and range shapes of an encoded dense map.
    pub(super) fn map_parts(&self, t: Ty) -> Option<(Shape, Shape)> {
        let s = self.shape_of(t)?;
        map_dims(s)?;
        match s {
            Shape::Map { key, range, .. } => Some(((**key).clone(), (**range).clone())),
            _ => None,
        }
    }

    /// Key, range, and witness of an encoded dense map.
    pub(super) fn map_info(&self, t: Ty) -> Option<(Shape, Shape, FcnWitness)> {
        let s = self.shape_of(t)?;
        map_dims(s)?;
        match s {
            Shape::Map { key, range, witness, .. } => Some(((**key).clone(), (**range).clone(), *witness)),
            _ => None,
        }
    }

    /// Key, range, max_card, witness, and dims of an encoded sorted map.
    pub(super) fn sorted_map_info(&self, t: Ty) -> Option<(Shape, Shape, usize, FcnWitness, tlx_layout::layout::SortedMapDims)> {
        let s = self.shape_of(t)?;
        let dims = sorted_map_dims(s)?;
        match s {
            Shape::Map { key, range, max_card, witness } => Some(((**key).clone(), (**range).clone(), *max_card, *witness, dims)),
            _ => None,
        }
    }

    /// Empty map encoding of shape `sid`, setting the trailing dynamic witness
    /// word to `1` when `insert_w == Some(1)` (enumerated witness).
    pub(super) fn empty_map_enc(&self, sid: ShapeId, insert_w: Option<u64>) -> Expr {
        if insert_w == Some(1) {
            let mut words = vec![0u64; self.words(sid) as usize];
            *words.last_mut().unwrap() = 1;
            Expr::new(Ty::Enc(sid), ExprKind::ConstWords(words.into()))
        } else {
            self.zero_enc(sid)
        }
    }

    /// `[m EXCEPT ![v]... = val]` when constant key `v` is statically absent
    /// from `m`'s key universe: returns `m` unchanged if `m`'s witness admits
    /// `v`, or fails with TLC's tuple-index error if not (checking the dynamic
    /// witness word and `non_empty(self)` when `witness == FcnWitness::Dynamic`).
    fn map_absent_const_except(
        &mut self,
        m: Expr,
        msid: ShapeId,
        key: &Shape,
        witness: FcnWitness,
        v: &Value,
        non_empty: impl FnOnce(&mut Self) -> Expr,
    ) -> Option<Expr> {
        use FcnWitness as W;
        if !consts::with_const_fuel(|| v.normalize()).is_ok_and(|n| typed::comparable(key, &n)) {
            return None;
        }
        let mty = m.ty;
        let fail = || Expr::new(mty, ExprKind::Fail("Attempted to access tuple at a non integral index".into()));
        Some(match witness {
            W::Enumerated => m,
            W::Interval => {
                if matches!(v, Value::Int(_)) {
                    m
                } else {
                    fail()
                }
            }
            W::Dynamic => {
                let admit_empty = tlx_value::plan::Witness::Tuple.key_type().admits(v);
                let admit_nonempty = crate::types::map_canonical_witness(key).key_type().admits(v);
                if admit_empty && admit_nonempty {
                    m
                } else {
                    let w_off = self.words(msid) as usize - 1;
                    let w_word = self.int_word(m.clone(), w_off, 1);
                    let is_enum = eq(w_word, int_lit(1));
                    let ok = if !admit_empty && !admit_nonempty { is_enum } else { or(vec![is_enum, non_empty(self)]) };
                    Expr::new(mty, ExprKind::If(ok, m, fail()))
                }
            }
        })
    }

    /// Project the domain of an encoded dense or sorted `Shape::Map` `m` into
    /// `Shape::Set` shape `dom_sid` (element shape `dst_key`).
    ///
    /// Uses a direct presence slice (`Slice` / `bitset_retype`) or `SortedMapDom`
    /// when `m`'s key representation already matches `dom_sid`, and falls back
    /// to `MapSet` over `m`'s keys when re-encoding into another destination key
    /// shape or projecting a sorted map whose key has a bitset universe.
    /// Callers enforce any `SetMode::Exact` witness check.
    pub(super) fn map_domain_into_set(&mut self, m: Expr, dst_key: &Shape, dom_sid: ShapeId) -> Option<Expr> {
        let bits = tlx_layout::layout::bitset_universe(dst_key).is_some();
        if let Some((key, _)) = self.map_parts(m.ty) {
            if bits && key == *dst_key {
                let d = self.map_domain(m, &key);
                return if d.ty == Ty::Enc(dom_sid) { Some(d) } else { self.bitset_retype(&d, dom_sid) };
            }
            if bits && !rankable(dst_key) {
                return None;
            }
            let dom = self.map_domain(m, &key);
            let (src, ety) = self.typed_iter_in(dom, true);
            if !src.is_typed_source() {
                return None;
            }
            let t = self.temp(ety);
            let x = temp_ref(ety, t);
            let elem = if bits { self.map_key_rank(dst_key, x, false)? } else { self.sorted_map_coerce_key(dst_key, x) };
            return Some(Expr::new(Ty::Enc(dom_sid), ExprKind::MapSet { bind: t, set: src, elem, cond: None }));
        }
        let (key, _, max_card, _, _) = self.sorted_map_info(m.ty)?;
        if !bits && key == *dst_key {
            if let Some(Shape::Set { max_card: dst_mc, .. }) = self.shape_of(Ty::Enc(dom_sid)).cloned() {
                if max_card == dst_mc {
                    return Some(Expr::new(Ty::Enc(dom_sid), ExprKind::SortedMapDom(m)));
                }
            }
        }
        if bits && !rankable(dst_key) {
            return None;
        }
        let ksid = self.sid(&key);
        let src = Expr::new(Ty::Val, ExprKind::SortedMapKeys { map: m, plan: None });
        let t = self.temp(Ty::Enc(ksid));
        let x = temp_ref(Ty::Enc(ksid), t);
        let elem = if bits { self.map_key_rank(dst_key, x, false)? } else { self.sorted_map_coerce_key(dst_key, x) };
        Some(Expr::new(Ty::Enc(dom_sid), ExprKind::MapSet { bind: t, set: src, elem, cond: None }))
    }

    /// Project the domain of an encoded dense or sorted `Shape::Map` `m` into
    /// its natural `Shape::Set` encoding (`map_domain_shape` when the key has a
    /// bitset universe, else `sorted_map_domain_shape`). When
    /// `allow_sorted_bitset` is false, sorted maps whose key has a bitset
    /// universe return `None`. Callers enforce any `SetMode::Exact` witness
    /// check.
    pub(super) fn map_domain_set(&mut self, m: Expr, allow_sorted_bitset: bool) -> Option<Expr> {
        let Shape::Map { key, max_card, .. } = self.shape_of(m.ty)?.clone() else { return None };
        let bits = tlx_layout::layout::bitset_universe(&key).is_some();
        if !allow_sorted_bitset && bits && self.sorted_map_info(m.ty).is_some() {
            return None;
        }
        let dom_shape = if bits { map_domain_shape(&key) } else { sorted_map_domain_shape(&key, max_card) };
        let dsid = self.sid(&dom_shape);
        self.map_domain_into_set(m, &key, dsid)
    }

    /// If `e` is `DOMAIN m` (or `BagToSet(m)`) for an enumerated sorted map `m`
    /// (either `SortedMapDom(m)` or a boxed `ValOp(Domain | BagToSet, [m])` when
    /// `m`'s key has a bitset universe), return `m`.
    pub(super) fn peel_sorted_map_domain(&self, e: &Expr) -> Option<Expr> {
        match &*e.kind {
            ExprKind::SortedMapDom(m) => Some(m.clone()),
            ExprKind::ValOp { op: op @ (B::Domain | B::BagToSet), args } if !self.ip.is_builtin_overridden(*op) && args.len() == 1 => {
                let m = match &*args[0].kind {
                    ExprKind::Convert(inner) if args[0].ty == Ty::Val => inner,
                    _ => &args[0],
                };
                matches!(self.sorted_map_info(m.ty), Some((_, _, _, FcnWitness::Enumerated, _))).then(|| m.clone())
            }
            _ => None,
        }
    }

    /// Coerce a lowered key expression into the sorted map's key encoding.
    pub(super) fn sorted_map_coerce_key(&mut self, key: &Shape, x: Expr) -> Expr {
        let ksid = self.sid(key);
        match x.ty {
            Ty::Enc(s) if s == ksid => x,
            Ty::Enc(_) => self.recode(&x, ksid).or_else(|| self.union_arm_coerce(&x, ksid)).unwrap_or_else(|| self.coerce_enc(x, ksid)),
            _ => self.coerce_enc(x, ksid),
        }
    }

    /// Lower a key HIR expression into the sorted map's key encoding.
    pub(super) fn sorted_map_key_hir(&mut self, key: &Shape, e: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let ksid = self.sid(key);
        let x = if self.constructs(e, env) { self.expr_into(e, env, st, ksid) } else { self.expr(e, env, st) };
        self.sorted_map_coerce_key(key, x)
    }

    /// `m[k]` on a sorted map `m` for an encoded key `k`.
    pub(super) fn sorted_map_get(&mut self, m: Expr, key: Expr, range: &Shape) -> Expr {
        let rsid = self.sid(range);
        Expr::new(Ty::Enc(rsid), ExprKind::SortedMapGet { base: m, key })
    }

    /// `[m EXCEPT ![k]... = val]` on a sorted map `m`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn sorted_map_except(
        &mut self,
        m: Expr,
        k: Expr,
        rest: &[select::LoweredExceptKey],
        val: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let Ty::Enc(msid) = m.ty else { return None };
        let (key, range, max_card, witness, _) = self.sorted_map_info(m.ty)?;
        if !typed::shapes_comparable(&key, &key) {
            return None;
        }
        let ksid = self.sid(&key);
        let k_enc = if let ExprKind::Const(v) = &*k.kind {
            if let Some(cw) = self.const_words_semantic(v, ksid) {
                cw
            } else {
                let m_for_len = m.clone();
                return self.map_absent_const_except(m, msid, &key, witness, v, |this| {
                    let len = this.int_word(m_for_len, 0, max_card as i64);
                    Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, len, int_lit(0)))
                });
            }
        } else {
            if let Some(ks) = self.shape_of(k.ty) {
                if !typed::shapes_comparable(&key, ks) {
                    return None;
                }
            }
            self.sorted_map_coerce_key(&key, k)
        };
        let (k_enc, bind) = self.share(k_enc);
        let old = self.sorted_map_get(m.clone(), k_enc.clone(), &range);
        let v = self.with_guarded_branch(true, |this| this.except_path(old, rest, val, env, st))?;
        let ty = m.ty;
        let plan = self.typing.sorted_map_put_plan(ty, Absent::Unchanged, true, None)?;
        Some(let_in(bind, Expr::new(ty, ExprKind::SortedMapPut { base: m, key: k_enc, value: v, plan })))
    }

    /// `[x \in S |-> body]` into sorted map shape `sid`.
    fn sorted_map_build_into(&mut self, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        let (key, range, max_card, map_w, _) = self.sorted_map_info(Ty::Enc(sid))?;
        let [b] = bounds else { return None };
        if !binders::single_binder(b) {
            return None;
        }
        let dw = self.domain_witness(&b.set, env, st)?;
        let witness = map_witness_word(map_w, dw)?;
        let s = if self.constructs(&b.set, env) && tlx_layout::layout::bitset_universe(&key).is_none() {
            let dsid = self.sid(&sorted_map_domain_shape(&key, max_card));
            self.expr_into(&b.set, env, st, dsid)
        } else {
            self.expr(&b.set, env, st)
        };
        let pure = !self.volatile_expr(body, env) && !self.expr_makes_strings(body, env);
        let (src, ety) = self.typed_iter_in(s, pure);
        if !src.is_typed_source() {
            return None;
        }
        let t = self.temp(ety);
        let x = temp_ref(ety, t);
        let k_enc = self.sorted_map_coerce_key(&key, x.clone());
        let (env2, check) = self.bind_elem(&b.vars, &x, env)?;
        let rsid = self.sid(&range);
        let v = self.expr_into(body, &env2, st, rsid);
        let value = binders::checked(check, self.coerce_enc(v, rsid));
        Some(Expr::new(Ty::Enc(sid), ExprKind::SortedMapBuild { bind: t, set: src, key: k_enc, value, witness }))
    }

    /// `base` with key `k` mapped to `v` (inserted if absent; overwritten iff `overwrite`),
    /// for sorted map shape `sid` (from `:>` / `@@`, so enumerated witness).
    /// When `base_first` is true (`f @@ (k :> v)`), evaluates `base`, then `k`, then `v`;
    /// otherwise (`(k :> v) @@ g` or `k :> v`), evaluates `k`, then `v`, then `base`.
    #[allow(clippy::too_many_arguments)]
    fn sorted_map_insert(
        &mut self,
        base: Expr,
        k: &hir::Expr,
        v: &hir::Expr,
        overwrite: bool,
        base_first: bool,
        env: &LEnv,
        st: &St,
        sid: ShapeId,
    ) -> Option<Expr> {
        let (key, range, _, witness, _) = self.sorted_map_info(Ty::Enc(sid))?;
        if witness == FcnWitness::Interval {
            return None;
        }
        let k_enc = self.sorted_map_key_hir(&key, k, env, st);
        let rsid = self.sid(&range);
        let value = self.expr_into(v, env, st, rsid);
        let value = self.coerce_enc(value, rsid);
        let insert_witness = (witness == FcnWitness::Dynamic).then_some(1);
        let plan = self.typing.sorted_map_put_plan(Ty::Enc(sid), Absent::Insert, overwrite, insert_witness)?;
        let (base, bind_b) = self.share(base);
        let (k_enc, bind_k) = self.share(k_enc);
        let (value, bind_v) = self.share(value);
        let put = Expr::new(Ty::Enc(sid), ExprKind::SortedMapPut { base, key: k_enc, value, plan });
        // `let_in` folds innermost-first (last binding runs first):
        // - `base_first`: `base` -> `k` -> `v`
        // - `!base_first`: `k` -> `v` -> `base`
        let out = if base_first {
            let_in(bind_v.into_iter().chain(bind_k).chain(bind_b), put)
        } else {
            let_in(bind_b.into_iter().chain(bind_v).chain(bind_k), put)
        };
        Some(out)
    }

    /// `DOMAIN m` for a map `m` with keys of shape `key`: the presence
    /// bitset at the start of its encoding.
    pub(super) fn map_domain(&mut self, m: Expr, key: &Shape) -> Expr {
        let dsid = self.sid(&map_domain_shape(key));
        Expr::new(Ty::Enc(dsid), ExprKind::Slice { base: m, loc: FieldLoc::Words(0) })
    }

    /// Rank of `x` in the universe of `key` (an integer expression; values
    /// outside the universe rank outside `0..|universe|` or fail at run
    /// time). `x` is brought into the key encoding first if necessary.
    pub(super) fn map_key_rank(&mut self, key: &Shape, x: Expr, semantic: bool) -> Option<Expr> {
        let ksid = self.sid(key);
        let dsid = self.sid(&map_domain_shape(key));
        let probe = self.zero_enc(dsid);
        let x = match x.ty {
            Ty::Enc(s) if s != ksid => self.recode(&x, ksid).or_else(|| self.union_arm_coerce(&x, ksid)).unwrap_or(x),
            // A boxed key: encoded at run time (a key outside the universe
            // is then a runtime error, and the interpreter takes over).
            Ty::Val if !matches!(&*x.kind, ExprKind::Const(_)) => self.coerce_enc(x, ksid),
            _ => x,
        };
        if let Some(r) = self.bit_rank(&probe, &x, semantic) {
            return Some(r);
        }
        let x = self.coerce_enc(x, ksid);
        self.bit_rank(&probe, &x, semantic)
    }

    /// `map_key_rank` of the key expression `e` (a constructor is built
    /// directly in the key encoding).
    pub(super) fn map_key_rank_hir(&mut self, key: &Shape, e: &hir::Expr, env: &LEnv, st: &St, semantic: bool) -> Option<Expr> {
        let x = if self.constructs(e, env) {
            let ksid = self.sid(key);
            self.expr_into(e, env, st, ksid)
        } else {
            self.expr(e, env, st)
        };
        self.map_key_rank(key, x, semantic)
    }

    /// `m[k]` for the key of rank `rank` (absent: runtime error).
    pub(super) fn map_get(&mut self, m: Expr, rank: Expr, range: &Shape) -> Expr {
        let rsid = self.sid(range);
        Expr::new(Ty::Enc(rsid), ExprKind::MapGet { base: m, rank })
    }

    /// `[m EXCEPT ![k]... = val]` on an encoded map `m` (already shared by
    /// the caller) with the first key `k` lowered: an absent key leaves
    /// `m` unchanged, except that empty maps reject non-integer keys
    /// (they decode as tuples).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn map_except(
        &mut self,
        m: Expr,
        k: Expr,
        rest: &[select::LoweredExceptKey],
        val: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let Ty::Enc(msid) = m.ty else { return None };
        let (key, range, witness) = self.map_info(m.ty)?;
        if !typed::shapes_comparable(&key, &key) {
            return None;
        }
        if let ExprKind::Const(v) = &*k.kind {
            if tlx_layout::layout::rank_semantic(&key, v).is_err() {
                // Key is comparable with the key universe and statically absent:
                // value expression is never evaluated.
                let m_for_dom = m.clone();
                let key_for_dom = key.clone();
                return self.map_absent_const_except(m, msid, &key, witness, v, |this| {
                    let dom = this.map_domain(m_for_dom, &key_for_dom);
                    let dsid = this.sid(&map_domain_shape(&key_for_dom));
                    not(eq(dom, this.zero_enc(dsid)))
                });
            }
        } else if let Some(ks) = self.shape_of(k.ty) {
            if !typed::shapes_comparable(&key, ks) {
                return None;
            }
        }
        let rank = self.map_key_rank(&key, k, true)?;
        let (rank, bind) = self.share(rank);
        let old = self.map_get(m.clone(), rank.clone(), &range);
        let v = self.with_guarded_branch(true, |this| this.except_path(old, rest, val, env, st))?;
        let ty = m.ty;
        let plan = self.typing.map_put_plan(ty, Absent::Unchanged, None);
        Some(let_in(bind, Expr::new(ty, ExprKind::MapPut { base: m, rank, value: v, plan })))
    }

    /// `[x \in S |-> body]` into map shape `sid`: `S` is any set that can
    /// be iterated with typed elements (typically built from `DOMAIN`s).
    pub(super) fn map_build_into(&mut self, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        if self.sorted_map_info(Ty::Enc(sid)).is_some() {
            if self.keep_lazy {
                return None;
            }
            return self.sorted_map_build_into(bounds, body, env, st, sid);
        }
        let (key, range, map_w) = self.map_info(Ty::Enc(sid))?;
        let [b] = bounds else { return None };
        if !binders::single_binder(b) {
            return None;
        }
        let dw = self.domain_witness(&b.set, env, st)?;
        let witness = map_witness_word(map_w, dw)?;
        let s = if self.constructs(&b.set, env) {
            let dsid = self.sid(&map_domain_shape(&key));
            self.expr_into(&b.set, env, st, dsid)
        } else {
            self.expr(&b.set, env, st)
        };
        if self.expr_unwind {
            return None;
        }
        // Preserve TLC iteration order whenever the body may create strings
        // or perform volatile effects; otherwise order only matters for
        // errors, which the interpreter reports.
        let pure = !self.volatile_expr(body, env) && !self.expr_makes_strings(body, env);
        let (src, ety) = self.typed_iter_in(s, pure);
        if !src.is_typed_source() {
            return None;
        }
        let t = self.temp(ety);
        if ety == Ty::Int {
            if let Shape::Int { lo, hi } = &key {
                self.temp_ranges.insert(t, (*lo, *hi));
            }
        }
        let x = temp_ref(ety, t);
        let rank = self.map_key_rank(&key, x.clone(), false)?;
        let (env2, check) = self.bind_elem(&b.vars, &x, env)?;
        let rsid = self.sid(&range);
        let v = self.with_keep_lazy(false, |this| this.expr_into(body, &env2, st, rsid));
        if self.expr_unwind || (self.keep_lazy && !self.total_filter_predicate(&v)) {
            return None;
        }
        let value = binders::checked(check, self.coerce_enc(v, rsid));
        if self.keep_lazy && !self.total_filter_predicate(&value) {
            return None;
        }
        Some(Expr::new(Ty::Enc(sid), ExprKind::MapBuild { bind: t, set: src, rank, value, witness }))
    }

    /// `DOMAIN s` of an expression `s` of sequence shape: the domain is the
    /// index range `1..Len(s)`, so its length is `Len(s)`. A sequence-shaped
    /// `[i \in DOMAIN s |-> body]` can then be built slot by slot
    /// (`construct::seq_fcn_into`, which takes this through `seq_domain_len`)
    /// instead of as a map over `s`'s key universe converted back to the
    /// sequence shape — that conversion is a host region.
    ///
    /// `Some(Len(s))` for `DOMAIN s` over a sequence (a boxed source has no
    /// shape and takes the other paths), `None` otherwise: the caller keeps
    /// the domain forms it already handles. Deciding needs `s` lowered,
    /// which has effects, so a decline leaves the frame exactly as it was
    /// (as `typed_sort_seq` does).
    pub(super) fn seq_domain_len_of_seq(&mut self, set: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        if self.ip.is_builtin_overridden(B::Domain) {
            return None;
        }
        let (p, penv) = self.peel(set, env)?;
        let H::Builtin { op: B::Domain, args } = &*p.kind else { return None };
        let [x] = &args[..] else { return None };
        let mark = self.frame.snapshot();
        let s = self.expr(x, &penv, st);
        if !matches!(self.shape_of(s.ty), Some(Shape::Seq { .. })) {
            self.frame.restore(mark);
            return None;
        }
        Some(Expr::new(Ty::Int, ExprKind::SeqLen(s)))
    }

    /// `base` with key `k` mapped to `v` (inserted if absent), for map
    /// shape `sid` (from `(k :> v) @@ g` or `k :> v`, so the result always has
    /// an enumerated witness and evaluates `k`, then `v`, then `base`).
    fn map_insert(&mut self, base: Expr, k: &hir::Expr, v: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        let (key, range, witness) = self.map_info(Ty::Enc(sid))?;
        if witness == FcnWitness::Interval {
            return None;
        }
        let rank = self.map_key_rank_hir(&key, k, env, st, false)?;
        let rsid = self.sid(&range);
        let value = self.expr_into(v, env, st, rsid);
        let value = self.coerce_enc(value, rsid);
        let insert_witness = (witness == FcnWitness::Dynamic).then_some(1);
        let plan = self.typing.map_put_plan(Ty::Enc(sid), Absent::Insert, insert_witness);
        let (base, bind_b) = self.share(base);
        let (rank, bind_r) = self.share(rank);
        let (value, bind_v) = self.share(value);
        let put = Expr::new(Ty::Enc(sid), ExprKind::MapPut { base, rank, value, plan });
        // `let_in` folds innermost-first (last binding runs first):
        // evaluate `k` (`rank`), then `v` (`value`), then `g` (`base`).
        Some(let_in(bind_b.into_iter().chain(bind_v).chain(bind_r), put))
    }

    /// `k :> v` into map shape `sid`.
    pub(super) fn map_single_into(&mut self, k: &hir::Expr, v: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        if let Some((_, _, _, witness, _)) = self.sorted_map_info(Ty::Enc(sid)) {
            if witness == FcnWitness::Interval {
                return None;
            }
            let empty = self.zero_enc(sid);
            return self.sorted_map_insert(empty, k, v, true, false, env, st, sid);
        }
        let (_, _, witness) = self.map_info(Ty::Enc(sid))?;
        if witness == FcnWitness::Interval {
            return None;
        }
        let empty = self.zero_enc(sid);
        self.map_insert(empty, k, v, env, st, sid)
    }

    /// `f @@ g` into map shape `sid` (`(k :> v) @@ g` and `f @@ (k :> v)` insert directly).
    pub(super) fn map_merge_into(&mut self, f: &hir::Expr, g: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        if let Some((_, _, _, witness, _)) = self.sorted_map_info(Ty::Enc(sid)) {
            if witness == FcnWitness::Interval {
                return None;
            }
            if !self.ip.is_builtin_overridden(B::ColonGt) {
                if let Some((p, penv)) = self.peel(f, env) {
                    if let H::Builtin { op: B::ColonGt, args } = &*p.kind {
                        let base = self.expr_into(g, env, st, sid);
                        return self.sorted_map_insert(base, &args[0], &args[1], true, false, &penv, st, sid);
                    }
                }
                if let Some((p, penv)) = self.peel(g, env) {
                    if let H::Builtin { op: B::ColonGt, args } = &*p.kind {
                        let base = self.expr_into(f, env, st, sid);
                        return self.sorted_map_insert(base, &args[0], &args[1], false, true, &penv, st, sid);
                    }
                }
            }
            let a = self.expr_into(f, env, st, sid);
            let b = self.expr_into(g, env, st, sid);
            return Some(Expr::new(Ty::Enc(sid), ExprKind::SortedMapMerge(a, b)));
        }
        let (_, _, witness) = self.map_info(Ty::Enc(sid))?;
        if witness == FcnWitness::Interval {
            return None;
        }
        if let Some((p, penv)) = self.peel(f, env) {
            if let H::Builtin { op: B::ColonGt, args } = &*p.kind {
                if !self.ip.is_builtin_overridden(B::ColonGt) {
                    let base = self.expr_into(g, env, st, sid);
                    return self.map_insert(base, &args[0], &args[1], &penv, st, sid);
                }
            }
        }
        let a = self.expr_into(f, env, st, sid);
        let b = self.expr_into(g, env, st, sid);
        Some(Expr::new(Ty::Enc(sid), ExprKind::MapMerge(a, b)))
    }

    /// Prepare source-map entry iteration `(bind_temp, iter_src, key_expr, slot_expr)`
    /// over an encoded dense or sorted map `xs`. `semantic_rank` selects the
    /// `map_key_rank` mode on dense maps (`false` for coercion, `true` for
    /// membership).
    fn map_entry_iter(&mut self, xs: Expr, key: &Shape, range: &Shape, semantic_rank: bool) -> Option<(Temp, Expr, Expr, Expr)> {
        if self.sorted_map_info(xs.ty).is_some() {
            let ksid = self.sid(key);
            let it = Expr::new(Ty::Val, ExprKind::SortedMapKeys { map: xs.clone(), plan: None });
            let t = self.temp(Ty::Enc(ksid));
            let e = temp_ref(Ty::Enc(ksid), t);
            let slot = self.sorted_map_get(xs, e.clone(), range);
            Some((t, it, e, slot))
        } else {
            let dom = self.map_domain(xs.clone(), key);
            let (it, ety) = self.typed_iter_in(dom, true);
            if !it.is_typed_source() {
                return None;
            }
            let t = self.temp(ety);
            let e = temp_ref(ety, t);
            let rank = self.map_key_rank(key, e.clone(), semantic_rank)?;
            let slot = self.map_get(xs, rank, range);
            Some((t, it, e, slot))
        }
    }

    /// Prepare source-map iteration `(bind_temp, iter_src, key_expr, coerced_val)`
    /// for coercing an encoded dense or sorted map `xs` into a destination map
    /// with range encoding `dst_rsid`.
    fn map_coerce_source(&mut self, xs: Expr, src_key: &Shape, src_range: &Shape, dst_rsid: ShapeId) -> Option<(Temp, Expr, Expr, Expr)> {
        let (t, it, e, v) = self.map_entry_iter(xs, src_key, src_range, false)?;
        let value = self.coerce_enc(v, dst_rsid);
        Some((t, it, e, value))
    }

    /// Coerce a fixed-domain function, tuple, or record `xs` (of shape `src`)
    /// slot by slot into a dense or sorted map of shape `sid`.
    #[allow(clippy::too_many_arguments)]
    fn coerce_fixed_into_map(
        &mut self,
        xs: &Expr,
        src: &Shape,
        sid: ShapeId,
        rsid: ShapeId,
        dst_w: FcnWitness,
        max_entries: usize,
        mut put: impl FnMut(&mut Self, Expr, &Value, Expr, Option<u64>) -> Option<Expr>,
    ) -> Option<Expr> {
        let insert_w = fixed_to_map_witness(src, dst_w)?;
        let slots = self.slots(src)?;
        if slots.len() > max_entries {
            return None;
        }
        let mut acc = self.empty_map_enc(sid, insert_w);
        for (k, loc, sh) in slots {
            let ssid = self.sid(&sh);
            let slot = Expr::new(Ty::Enc(ssid), ExprKind::Slice { base: xs.clone(), loc });
            let value = self.coerce_enc(slot, rsid);
            acc = put(self, acc, &k, value, insert_w)?;
        }
        Some(acc)
    }

    /// An encoded function of another shape (a map over another key
    /// universe, or a fixed-domain function, tuple or record) converted to
    /// map shape `sid`; `None` if not possible statically.
    pub(super) fn map_coerce(&mut self, x: &Expr, sid: ShapeId) -> Option<Expr> {
        if self.sorted_map_info(Ty::Enc(sid)).is_some() {
            return self.sorted_map_coerce(x, sid);
        }
        let (key, range, dst_w) = self.map_info(Ty::Enc(sid))?;
        let src = self.shape_of(x.ty)?.clone();
        if !matches!(src, Shape::Map { .. } | Shape::Fcn { .. } | Shape::Tuple(_) | Shape::Record(_)) {
            return None;
        }
        let rsid = self.sid(&range);
        let (xs, bind) = self.share(x.clone());
        let out = if let Shape::Map { key: k2, range: r2, witness: src_w, .. } = &src {
            let build_w = map_witness_word(dst_w, *src_w)?;
            let (t, it, e, value) = self.map_coerce_source(xs, k2, r2, rsid)?;
            let to = self.map_key_rank(&key, e, false)?;
            Expr::new(Ty::Enc(sid), ExprKind::MapBuild { bind: t, set: it, rank: to, value, witness: build_w })
        } else {
            self.coerce_fixed_into_map(&xs, &src, sid, rsid, dst_w, MAX_COERCED_ENTRIES, |this, acc, k, value, insert_w| {
                // A key outside the universe: the value never fits.
                let r = tlx_layout::layout::rank(&key, k).ok()?;
                let plan = this.typing.map_put_plan(Ty::Enc(sid), Absent::Insert, insert_w);
                Some(Expr::new(Ty::Enc(sid), ExprKind::MapPut { base: acc, rank: int_lit(r as i64), value, plan }))
            })?
        };
        Some(let_in(bind, out))
    }

    /// Coerce an encoded map/function/tuple/record into sorted map shape `sid`.
    fn sorted_map_coerce(&mut self, x: &Expr, sid: ShapeId) -> Option<Expr> {
        let (key, range, max_card, dst_w, _) = self.sorted_map_info(Ty::Enc(sid))?;
        let src = self.shape_of(x.ty)?.clone();
        if !matches!(src, Shape::Map { .. } | Shape::Fcn { .. } | Shape::Tuple(_) | Shape::Record(_)) {
            return None;
        }
        let ksid = self.sid(&key);
        let rsid = self.sid(&range);
        let (xs, bind) = self.share(x.clone());
        let out = if let Shape::Map { key: k2, range: r2, witness: src_w, .. } = &src {
            let build_w = map_witness_word(dst_w, *src_w)?;
            let (t, it, e, value) = self.map_coerce_source(xs, k2, r2, rsid)?;
            let k_enc = self.sorted_map_coerce_key(&key, e);
            Expr::new(Ty::Enc(sid), ExprKind::SortedMapBuild { bind: t, set: it, key: k_enc, value, witness: build_w })
        } else {
            let limit = MAX_COERCED_ENTRIES.min(max_card);
            self.coerce_fixed_into_map(&xs, &src, sid, rsid, dst_w, limit, |this, acc, k, value, insert_w| {
                let k_words = this.const_words(k, ksid)?;
                let plan = this.typing.sorted_map_put_plan(Ty::Enc(sid), Absent::Insert, true, insert_w)?;
                Some(Expr::new(Ty::Enc(sid), ExprKind::SortedMapPut { base: acc, key: k_words, value, plan }))
            })?
        };
        Some(let_in(bind, out))
    }

    /// `x \in [dom -> range]` for a constant function set and an encoded
    /// map `x` (shape `shape`): the presence bitset is `dom`'s, and every
    /// slot is in `range`.
    pub(super) fn map_in_fcn_set(&mut self, x: &Expr, shape: &Shape, dom: &Value, range: &Value, depth: usize) -> Option<Expr> {
        let Shape::Map { key, range: rs, .. } = shape else { return None };
        let dims = map_dims(shape)?;
        let bw = dims.bitset_words;
        let ds = consts::with_const_fuel(|| tlx_value::ops::enumerate_normalized(dom)).ok()?;
        if ds.len() > MAX_COERCED_ENTRIES {
            return None;
        }
        if !ds.iter().all(|d| typed::comparable(key, d)) {
            return None;
        }
        let mut mask = vec![0u64; bw];
        let mut ranks = Vec::new();
        for d in &ds {
            // A domain element outside the universe is never in DOMAIN x.
            let Ok(r) = tlx_layout::layout::rank_semantic(key, d) else { return Some(bool_lit(false)) };
            mask[(r / 64) as usize] |= 1 << (r % 64);
            ranks.push(r as usize);
        }
        let dsid = self.sid(&map_domain_shape(key));
        let dom_x = self.map_domain(x.clone(), key);
        let mut parts = vec![eq(dom_x, Expr::new(Ty::Enc(dsid), ExprKind::ConstWords(mask.into())))];
        let rsid = self.sid(rs);
        for r in ranks {
            let slot = Expr::new(Ty::Enc(rsid), ExprKind::Slice { base: x.clone(), loc: dims.slot_loc(r) });
            parts.push(self.member_any(&slot, rsid, range, depth + 1)?);
        }
        Some(and_all(parts))
    }

    /// Evaluate domain HIR `d` into `binds` (preserving TLC's `[d -> r]`
    /// left-to-right evaluation order before `r`) and compare it extensionally
    /// against `dom_x` (of set shape `dsid`).
    #[allow(clippy::too_many_arguments)]
    fn map_domain_eq_hir(
        &mut self,
        dom_x: Expr,
        d: &hir::Expr,
        key: &Shape,
        max_card: usize,
        dsid: ShapeId,
        env: &LEnv,
        st: &St,
        binds: &mut Vec<(Temp, Expr)>,
    ) -> Option<Expr> {
        if let Some(v) = self.const_value(d, env) {
            if !v.is_set() {
                return None;
            }
            if let Some(c) = self.const_words_semantic(&v, dsid) {
                return Some(to_bool(self.typed_eq(c, dom_x)));
            }
            if consts::with_const_fuel(|| v.normalize()).is_ok_and(|n| typed::comparable(self.typing.shape(dsid), &n)) {
                return Some(bool_lit(false));
            }
            return Some(to_bool(self.typed_eq(const_expr(v), dom_x)));
        }
        if let Shape::Int { lo, hi } = *key {
            if !self.ip.is_builtin_overridden(B::DotDot) {
                if let Some((dp, dpenv)) = self.peel_call(d, env) {
                    if let H::Builtin { op: B::DotDot, args } = &*dp.kind {
                        if args.len() == 2 {
                            let mark = self.frame.snapshot();
                            let la_raw = self.expr(&args[0], &dpenv, st);
                            let lb_raw = self.expr(&args[1], &dpenv, st);
                            if let (Ok(la), Ok(lb)) = (self.as_int(la_raw), self.as_int(lb_raw)) {
                                let (la, bla) = self.share(la);
                                let (lb, blb) = self.share(lb);
                                if let Some(eq_expr) = self.int_set_eq_dotdot_parts(dom_x.clone(), la, lb, dsid, lo, hi, max_card) {
                                    binds.extend(bla);
                                    binds.extend(blb);
                                    return Some(eq_expr);
                                }
                            }
                            self.frame.restore(mark);
                        }
                    }
                }
            }
        }
        let dl = self.expr_into_mode(d, env, st, dsid, expr::SetMode::SetExt);
        let (dl, bd) = self.share(dl);
        binds.extend(bd);
        Some(to_bool(self.typed_eq(dl, dom_x)))
    }

    /// `x \in [d -> r]` (HIR function set with computed parts) for an
    /// encoded map `x`: `DOMAIN x = d /\ \A k \in DOMAIN x : x[k] \in r`.
    /// Evaluates `d` then `r` into `binds` (preserving TLC's `[d -> r]`
    /// evaluation order before any domain-mismatch short-circuit).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn map_in_fn_set_hir(
        &mut self,
        x: Expr,
        d: &hir::Expr,
        r: &hir::Expr,
        env: &LEnv,
        st: &St,
        depth: usize,
        binds: &mut Vec<(Temp, Expr)>,
    ) -> Option<Expr> {
        let (xs, bx) = self.share(x);
        binds.extend(bx);
        let Shape::Map { key, range, .. } = self.shape_of(xs.ty)?.clone() else { return None };
        let dom_x = self.map_domain_set(xs.clone(), true)?;
        let Ty::Enc(dsid) = dom_x.ty else { return None };
        let Shape::Set { max_card, .. } = *self.shape_of(dom_x.ty)? else { return None };
        let same_dom = self.map_domain_eq_hir(dom_x, d, &key, max_card, dsid, env, st, binds)?;
        let range_op = self.prepare_space_operand(r, env, st, binds)?;
        if is_false(&same_dom) {
            return Some(bool_lit(false));
        }
        let (t, it, _, slot) = self.map_entry_iter(xs, &key, &range, true)?;
        let m = to_bool(self.member_space_operand(slot, &range_op, env, st, depth + 1));
        let all = Expr::new(Ty::Bool, ExprKind::Forall { bind: t, set: it, body: m });
        Some(and_all(vec![same_dom, all]))
    }
}
