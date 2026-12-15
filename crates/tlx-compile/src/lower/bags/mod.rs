//! Native lowering for `Bags` and `BagsExt` builtins over dense (`map_dims`)
//! and sorted (`sorted_map_dims`) `Shape::Map` encodings.
//!
//! Submodules:
//! - `mod.rs`: shared bag metadata, key resolution, validity predicates,
//!   bag queries (`IsABag`, `BagToSet`, `BagIn`, `CopiesIn`, `BagCardinality`,
//!   `\sqsubseteq`), and `FoldBag`;
//! - `ops.rs`: bag-constructing operations (`SetToBag`, `\oplus`, `\ominus`),
//!   including point-update fast paths for `B (+) SetToBag({e1, ...})` and
//!   `B (-) SetToBag({e1, ...})`.
//!
//! Every lowered rule matches `tlx-eval` / TLC semantics (`tlx_eval::bags` and
//! `tlx_eval::builtins::bags`):
//! - Bag-producing operations (`SetToBag`, `\oplus`, `\ominus`) always yield
//!   an enumerated function witness (`FcnWitness::Enumerated`, or trailing
//!   dynamic witness word `1` for `FcnWitness::Dynamic`, never `Interval`).
//! - Range overflows (`count > hi`), 32-bit integer overflows, and cardinality
//!   overflows (`> max_card`) emit `Fail` / `TLX_ERR` so `EncModel` cleanly
//!   widens the layout and restarts (or delegates TLC errors to the
//!   interpreter).
//! - Operations that reject non-positive counts in TLC (`\oplus`,
//!   `BagCardinality`, `FoldBag`) and `\ominus` validate `count > 0` at run
//!   time whenever the map's inferred range has `lo <= 0`, failing to the
//!   interpreter on non-bags.

mod ops;

use tlx_layout::layout::bitset_universe;
use tlx_layout::FcnWitness;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir;
use tlx_value::Value;

use super::*;
use crate::types::{map_dims, map_domain_shape, sorted_map_dims, sorted_map_domain_shape};

/// Metadata of an encoded `Shape::Map` whose range is `Shape::Int { lo, hi }`.
#[derive(Clone)]
pub(super) struct MapBagInfo {
    pub(super) sid: ShapeId,
    pub(super) key: Shape,
    pub(super) range_lo: i64,
    pub(super) range_hi: i64,
    pub(super) range_sid: ShapeId,
    pub(super) max_card: usize,
    pub(super) witness: FcnWitness,
    pub(super) sorted: bool,
}

impl MapBagInfo {
    pub(super) fn range_shape(&self) -> Shape {
        Shape::Int { lo: self.range_lo, hi: self.range_hi }
    }

    pub(super) fn is_valid_dest(&self) -> bool {
        self.witness != FcnWitness::Interval
    }

    pub(super) fn insert_witness(&self) -> Option<u64> {
        (self.witness == FcnWitness::Dynamic).then_some(1)
    }
}

/// Resolved lookup key against a bag of shape `MapBagInfo`.
pub(super) enum BagKey {
    /// Key is comparable with the bag's key shape and statically absent.
    /// `pre` preserves evaluation of a non-trivial probe expression so any
    /// error while computing it is still reported.
    Absent { pre: Option<(Temp, Expr)> },
    /// Dense map key rank (`Ty::Int`, may be `< 0` or `>= universe` when absent).
    DenseRank(Expr),
    /// Sorted map key encoding (`Ty::Enc(ksid)`).
    ///
    /// When `guard` is `Some`, `pre` binds the unguarded probe expression once
    /// before checking `guard`, and `key` MUST only be evaluated when `guard`
    /// holds (avoiding spurious coercion failures on out-of-range integers or
    /// non-matching union arms).
    Sorted { pre: Option<(Temp, Expr)>, guard: Option<Expr>, key: Expr },
}

impl Lowerer<'_> {
    /// Extract `MapBagInfo` from a `Ty::Enc(sid)` whose shape is a dense or
    /// sorted `Shape::Map` with `Shape::Int` range.
    pub(super) fn map_bag_info(&mut self, ty: Ty) -> Option<MapBagInfo> {
        let Ty::Enc(sid) = ty else { return None };
        let s = self.typing.shape(sid).clone();
        let Shape::Map { key, range, max_card, witness } = &s else { return None };
        let Shape::Int { lo, hi } = **range else { return None };
        let sorted = if map_dims(&s).is_some() {
            false
        } else if sorted_map_dims(&s).is_some() {
            true
        } else {
            return None;
        };
        let range_sid = self.sid(range);
        Some(MapBagInfo {
            sid,
            key: (**key).clone(),
            range_lo: lo,
            range_hi: hi,
            range_sid,
            max_card: *max_card,
            witness: *witness,
            sorted,
        })
    }

    /// Bring a lowered bag expression `x` into an encoded `Shape::Map`
    /// (`MapBagInfo`). Already-encoded `Shape::Map` bags pass through directly;
    /// fixed-domain `Shape::Fcn` bags with `Shape::Int` range (e.g. a state
    /// variable holding a constant-domain `SetToBag(...)`) are coerced via
    /// `map_coerce` into `target` or a fresh `Shape::Map`.
    pub(super) fn as_map_bag(&mut self, x: Expr, target: Option<ShapeId>) -> Option<(Expr, MapBagInfo)> {
        if let Some(info) = self.map_bag_info(x.ty) {
            return Some((x, info));
        }
        let shape = self.shape_of(x.ty)?.clone();
        let Shape::Fcn { dom, range, witness, key_variants } = &shape else { return None };
        if !key_variants.is_empty() || !matches!(**range, Shape::Int { .. }) {
            return None;
        }
        if let Some(sid) = target {
            if let Some(coerced) = self.map_coerce(&x, sid) {
                if let Some(info) = self.map_bag_info(coerced.ty) {
                    return Some((coerced, info));
                }
            }
        }
        let mut key_it = dom.iter().map(Shape::of);
        let key = key_it.next().map_or(Shape::Never, |first| key_it.fold(first, |acc, s| acc.join(&s)));
        let ms = tlx_layout::shape::map_shape(key, (**range).clone(), dom.len(), *witness);
        if !matches!(ms, Shape::Map { .. }) {
            return None;
        }
        let sid = self.sid(&ms);
        let coerced = self.map_coerce(&x, sid)?;
        let info = self.map_bag_info(coerced.ty)?;
        Some((coerced, info))
    }

    /// Dispatch for `Bags` / `BagsExt` builtins in `typed_expr` (non-overridden).
    pub(super) fn typed_bag_op(&mut self, op: B, args: &[hir::Expr], env: &LEnv, st: &St, mode: expr::SetMode) -> Option<Expr> {
        match op {
            B::IsABag => self.typed_is_a_bag(&args[0], env, st),
            B::BagToSet => self.typed_bag_to_set(&args[0], env, st, mode),
            B::BagIn => self.typed_bag_in(&args[0], &args[1], false, env, st),
            B::CopiesIn => self.typed_bag_in(&args[0], &args[1], true, env, st),
            B::BagCardinality => self.typed_bag_cardinality(&args[0], env, st),
            B::SqSubseteq => self.typed_sq_subseteq(&args[0], &args[1], env, st),
            B::SetToBag => self.typed_set_to_bag(&args[0], env, st),
            B::BagCup => self.lower_bag_cup(&args[0], &args[1], env, st, None),
            B::BagDiff => self.lower_bag_diff(&args[0], &args[1], env, st, None),
            B::FoldBag => self.typed_fold_bag(args, env, st, None),
            _ => None,
        }
    }

    /// Destination-driven construction for `SetToBag`, `BagCup`, and `BagDiff`
    /// into a `Shape::Map` encoding `sid` (`expr_into_mode`).
    pub(super) fn bag_into(&mut self, op: B, args: &[hir::Expr], env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        match op {
            B::SetToBag => self.set_to_bag_into(&args[0], env, st, sid),
            B::BagCup => self.lower_bag_cup(&args[0], &args[1], env, st, Some(sid)),
            B::BagDiff => self.lower_bag_diff(&args[0], &args[1], env, st, Some(sid)),
            _ => None,
        }
    }

    /// Destination-driven `BagToSet(b)` into a `Shape::Set` encoding `sid`.
    pub(super) fn bag_to_set_into(&mut self, b: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId, mode: expr::SetMode) -> Option<Expr> {
        let dom = self.typed_bag_to_set(b, env, st, mode)?;
        Some(self.coerce_enc(dom, sid))
    }

    // ------------------------------------------------------------------
    // Shared bag primitives (keys, counts, validity, cardinality guards)
    // ------------------------------------------------------------------

    /// Unboxed integer `m[rank]` on a dense map bag.
    pub(super) fn dense_bag_get_int(&mut self, m: Expr, rank: Expr, info: &MapBagInfo) -> Option<Expr> {
        let raw = self.map_get(m, rank, &info.range_shape());
        self.as_int(raw).ok()
    }

    /// Unboxed integer `m[key]` on a sorted map bag.
    pub(super) fn sorted_bag_get_int(&mut self, m: Expr, key: Expr, info: &MapBagInfo) -> Option<Expr> {
        let raw = self.sorted_map_get(m, key, &info.range_shape());
        self.as_int(raw).ok()
    }

    /// Iteration source over the present keys of bag `b`. When `pure` is false,
    /// iterates in exact TLC normalized domain order (returning `None` if no
    /// native TLC ordering plan exists).
    pub(super) fn bag_keys_iter(&mut self, b: Expr, info: &MapBagInfo, pure: bool) -> Option<(Expr, Ty)> {
        if info.sorted {
            let ksid = self.sid(&info.key);
            if pure || crate::encoded_order::order_safe(&info.key) {
                return Some((Expr::new(Ty::Val, ExprKind::SortedMapKeys { map: b, plan: None }), Ty::Enc(ksid)));
            }
            let plan =
                self.order_plans.entry((info.key.clone(), false)).or_insert_with(|| crate::encoded_order::plan(&info.key)).clone()?;
            return Some((Expr::new(Ty::Val, ExprKind::SortedMapKeys { map: b, plan: Some(plan) }), Ty::Enc(ksid)));
        }
        let dom = self.map_domain(b, &info.key);
        let (src, ety) = self.typed_iter_in(dom, pure);
        src.is_typed_source().then_some((src, ety))
    }

    /// Unboxed integer count `b[k]` where `k` is already known to be in
    /// `DOMAIN b` (bound by `bag_keys_iter`).
    pub(super) fn bag_present_count(&mut self, b: Expr, info: &MapBagInfo, k: Expr) -> Option<Expr> {
        if info.sorted {
            self.sorted_bag_get_int(b, k, info)
        } else {
            let rank = self.map_key_rank(&info.key, k, false)?;
            self.dense_bag_get_int(b, rank, info)
        }
    }

    /// Boolean IR expression checking that every present entry in `b` has
    /// count `> 0`. Returns `None` if keys cannot be iterated natively.
    pub(super) fn all_counts_positive(&mut self, b: Expr, info: &MapBagInfo) -> Option<Expr> {
        if info.range_lo >= 1 {
            return Some(bool_lit(true));
        }
        let (bs, bind) = self.share(b);
        let (src, ety) = self.bag_keys_iter(bs.clone(), info, true)?;
        let t = self.temp(ety);
        let c = self.bag_present_count(bs, info, temp_ref(ety, t))?;
        let pos = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, c, int_lit(0)));
        Some(let_in(bind, Expr::new(Ty::Bool, ExprKind::Forall { bind: t, set: src, body: pos })))
    }

    /// Guard `body` so that if `info.range_lo <= 0` and any entry in `bs` has
    /// count `<= 0`, execution emits `Fail` (delegating to the interpreter).
    pub(super) fn require_valid_bag(&mut self, bs: Expr, info: &MapBagInfo, body: Expr) -> Option<Expr> {
        if info.range_lo >= 1 {
            return Some(body);
        }
        let ok = self.all_counts_positive(bs, info)?;
        let fail = Expr::new(body.ty, ExprKind::Fail("value is not a bag".into()));
        Some(Expr::new(body.ty, ExprKind::If(ok, body, fail)))
    }

    /// Enforce `max_card` on a newly constructed dense `Shape::Map` when
    /// `max_card < universe` (sorted maps enforce `max_card` inside their IR
    /// primitives).
    pub(super) fn map_card_checked(&mut self, m: Expr, info: &MapBagInfo) -> Expr {
        if info.sorted {
            return m;
        }
        let Some(u) = bitset_universe(&info.key) else { return m };
        if info.max_card as u64 >= u {
            return m;
        }
        let (ms, bind) = self.share(m);
        let dom = self.map_domain(ms.clone(), &info.key);
        let card = Expr::new(Ty::Int, ExprKind::BitCard(dom));
        let fits = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, card, int_lit(info.max_card as i64)));
        let fail = Expr::new(ms.ty, ExprKind::Fail("map larger than the layout allows".into()));
        let_in(bind, Expr::new(ms.ty, ExprKind::If(fits, ms, fail)))
    }

    /// Shape of a non-constant lowered key expression (for comparability
    /// checks against a bag's key shape).
    fn key_expr_shape(&self, x: &Expr) -> Option<Shape> {
        match x.ty {
            Ty::Int => Some(Shape::Int { lo: i32::MIN as i64, hi: i32::MAX as i64 }),
            Ty::Bool => Some(Shape::Bool),
            Ty::Enc(_) => self.shape_of(x.ty).cloned(),
            Ty::Val => None,
        }
    }

    /// Resolve a lowered key expression `x` (with optional HIR source `src` for
    /// direct constructor lowering) against a bag's key shape, verifying TLC
    /// comparability.
    pub(super) fn resolve_bag_key(&mut self, info: &MapBagInfo, x: Expr, src: Option<&hir::Expr>, env: &LEnv, st: &St) -> Option<BagKey> {
        let ksid = self.sid(&info.key);
        if let ExprKind::Const(v) = &*x.kind {
            if !v.normalize().is_ok_and(|n| typed::comparable(&info.key, &n)) {
                return None;
            }
            return if !info.sorted {
                match tlx_layout::layout::rank_semantic(&info.key, v) {
                    Ok(r) => Some(BagKey::DenseRank(int_lit(r as i64))),
                    Err(_) => Some(BagKey::Absent { pre: None }),
                }
            } else {
                match self.const_words_semantic(v, ksid) {
                    Some(cw) => Some(BagKey::Sorted { pre: None, guard: None, key: cw }),
                    None => Some(BagKey::Absent { pre: None }),
                }
            };
        }
        // Check comparability before any coercion.
        let xs = self.key_expr_shape(&x);
        if let Some(xs) = &xs {
            if !typed::shapes_comparable(xs, &info.key) {
                return None;
            }
            if typed::no_common_value(xs, &info.key) {
                let (_, pre) = self.share(x);
                return Some(BagKey::Absent { pre });
            }
        } else if src.is_none_or(|e| !self.constructs(e, env)) {
            return None;
        }
        if !info.sorted {
            let x = match src {
                Some(e) if x.ty != Ty::Enc(ksid) && self.constructs(e, env) => self.expr_into(e, env, st, ksid),
                _ => x,
            };
            let dsid = self.sid(&map_domain_shape(&info.key));
            let probe = self.zero_enc(dsid);
            let rank = self.bit_rank(&probe, &x, true).or_else(|| self.map_key_rank(&info.key, x, true))?;
            return Some(BagKey::DenseRank(rank));
        }
        // Sorted map: check inline integer bounds when probing with a wider integer
        // so out-of-range keys answer absent natively instead of failing.
        if let Shape::Int { lo, hi } = info.key {
            if let Ok(xi) = self.as_int(x.clone()) {
                let (xi, pre) = self.share(xi);
                let ge = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, xi.clone(), int_lit(lo)));
                let le = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, xi.clone(), int_lit(hi)));
                let key = Expr::new(Ty::Enc(ksid), ExprKind::Convert(xi));
                return Some(BagKey::Sorted { pre, guard: Some(and(vec![ge, le])), key });
            }
        }
        // Sorted map: when probing a single-kind bag with a wider `Shape::Union`
        // (e.g. `LET b == SetToBag({vote_msg}) IN msgs (+) b`), guard on the
        // matching union arm whenever every other arm is disjoint from `info.key`.
        if let (Some(Shape::Union(arms)), false) = (&xs, matches!(info.key, Shape::Union(_))) {
            if let Some(arm_idx) = arms.iter().position(|a| a.kind_key().is_some() && a.kind_key() == info.key.kind_key()) {
                if arms.iter().enumerate().all(|(i, a)| i == arm_idx || typed::no_common_value(a, &info.key)) {
                    let (xu, pre) = self.share(x);
                    let tag = Expr::new(Ty::Int, ExprKind::Rank(xu.clone()));
                    let is_arm = eq(tag, int_lit(arm_idx as i64));
                    let asid = self.sid(&arms[arm_idx]);
                    let payload = Expr::new(Ty::Enc(asid), ExprKind::Slice { base: xu, loc: FieldLoc::Words(1) });
                    let key = self.sorted_map_coerce_key(&info.key, payload);
                    return Some(BagKey::Sorted { pre, guard: Some(is_arm), key });
                }
            }
        }
        let key = match src {
            Some(e) if x.ty != Ty::Enc(ksid) && self.constructs(e, env) => self.expr_into(e, env, st, ksid),
            _ => self.sorted_map_coerce_key(&info.key, x),
        };
        Some(BagKey::Sorted { pre: None, guard: None, key })
    }

    /// Lower `CopiesIn(k, bs)` for an already-shared bag `bs` and resolved
    /// `BagKey`.
    pub(super) fn copies_in_resolved(&mut self, bs: Expr, info: &MapBagInfo, key: BagKey) -> Option<Expr> {
        match key {
            BagKey::Absent { pre } => Some(let_in(pre, int_lit(0))),
            BagKey::DenseRank(rank) => {
                let (r, br) = self.share(rank);
                let dom = self.map_domain(bs.clone(), &info.key);
                let present = Expr::new(Ty::Bool, ExprKind::BitMember { set: dom, rank: r.clone() });
                let count = self.dense_bag_get_int(bs, r, info)?;
                Some(let_in(br, Expr::new(Ty::Int, ExprKind::If(present, count, int_lit(0)))))
            }
            BagKey::Sorted { pre, guard, key } => {
                let (k, bk) = self.share(key);
                let present = Expr::new(Ty::Bool, ExprKind::SortedMapMember { base: bs.clone(), key: k.clone() });
                let count = self.sorted_bag_get_int(bs, k, info)?;
                let lookup = let_in(bk, Expr::new(Ty::Int, ExprKind::If(present, count, int_lit(0))));
                let guarded = match guard {
                    Some(g) => Expr::new(Ty::Int, ExprKind::If(g, lookup, int_lit(0))),
                    None => lookup,
                };
                Some(let_in(pre, guarded))
            }
        }
    }

    /// Lower `BagIn(k, bs)` for an already-shared bag `bs` and resolved
    /// `BagKey`.
    fn bag_in_resolved(&mut self, bs: Expr, info: &MapBagInfo, key: BagKey) -> Option<Expr> {
        match key {
            BagKey::Absent { pre } => Some(let_in(pre, bool_lit(false))),
            BagKey::DenseRank(rank) => {
                let (r, br) = self.share(rank);
                let dom = self.map_domain(bs.clone(), &info.key);
                let present = Expr::new(Ty::Bool, ExprKind::BitMember { set: dom, rank: r.clone() });
                if info.range_lo >= 1 {
                    return Some(let_in(br, present));
                }
                let count = self.dense_bag_get_int(bs, r, info)?;
                let pos = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, count, int_lit(0)));
                Some(let_in(br, and(vec![present, pos])))
            }
            BagKey::Sorted { pre, guard, key } => {
                let (k, bk) = self.share(key);
                let present = Expr::new(Ty::Bool, ExprKind::SortedMapMember { base: bs.clone(), key: k.clone() });
                let inner = if info.range_lo >= 1 {
                    present
                } else {
                    let count = self.sorted_bag_get_int(bs, k, info)?;
                    let pos = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, count, int_lit(0)));
                    and(vec![present, pos])
                };
                let lookup = let_in(bk, inner);
                let guarded = match guard {
                    Some(g) => and(vec![g, lookup]),
                    None => lookup,
                };
                Some(let_in(pre, guarded))
            }
        }
    }

    /// Materialize the domain of bag `bs` as a `Shape::Set` of shape `dom_sid`
    /// (`bitset` if `bitset_universe(&dst_key).is_some()`, else sorted-array
    /// set of `dst_key` with `max_card`).
    pub(super) fn bag_domain_as_set(&mut self, bs: Expr, info: &MapBagInfo, dst_key: &Shape, dom_sid: ShapeId) -> Option<Expr> {
        let bits = bitset_universe(dst_key).is_some();
        if !info.sorted && bits {
            let d = self.map_domain(bs, &info.key);
            return if d.ty == Ty::Enc(dom_sid) { Some(d) } else { self.bitset_retype(&d, dom_sid) };
        }
        if info.sorted && !bits && info.key == *dst_key && info.witness == FcnWitness::Enumerated {
            if let Some(Shape::Set { max_card, .. }) = self.shape_of(Ty::Enc(dom_sid)).cloned() {
                if info.max_card == max_card {
                    return Some(Expr::new(Ty::Enc(dom_sid), ExprKind::SortedMapDom(bs)));
                }
            }
        }
        let (src, ety) = self.bag_keys_iter(bs, info, true)?;
        let t = self.temp(ety);
        let x = temp_ref(ety, t);
        let elem = if bits { self.map_key_rank(dst_key, x, false)? } else { self.sorted_map_coerce_key(dst_key, x) };
        Some(Expr::new(Ty::Enc(dom_sid), ExprKind::MapSet { bind: t, set: src, elem, cond: None }))
    }

    // ------------------------------------------------------------------
    // Queries: IsABag, BagToSet, BagIn, CopiesIn, BagCardinality, \sqsubseteq
    // ------------------------------------------------------------------

    /// `IsABag(b)`.
    fn typed_is_a_bag(&mut self, b: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let mark = self.frame.snapshot();
        let bl = self.expr(b, env, st);
        if matches!(bl.ty, Ty::Int | Ty::Bool) {
            return Some(self.after_eval(bl, bool_lit(false)));
        }
        let Some(shape) = self.shape_of(bl.ty).cloned() else {
            self.frame.restore(mark);
            return None;
        };
        if matches!(shape, Shape::Bool | Shape::Int { .. } | Shape::Atom(_) | Shape::Set { .. }) {
            return Some(self.after_eval(bl, bool_lit(false)));
        }
        if let Some(info) = self.map_bag_info(bl.ty) {
            if info.range_lo >= 1 {
                return Some(self.after_eval(bl, bool_lit(true)));
            }
            if let Some(ok) = self.all_counts_positive(bl, &info) {
                return Some(ok);
            }
            self.frame.restore(mark);
            return None;
        }
        if let Shape::Map { key, range, max_card, .. } = &shape {
            // A map whose range cannot hold any integer is a bag iff its domain is empty.
            let non_int = matches!(
                **range,
                Shape::Never
                    | Shape::Bool
                    | Shape::Atom(_)
                    | Shape::Set { .. }
                    | Shape::Seq { .. }
                    | Shape::Tuple(_)
                    | Shape::Record(_)
                    | Shape::Fcn { .. }
                    | Shape::Map { .. }
            );
            if non_int {
                let card = if map_dims(&shape).is_some() {
                    let dom = self.map_domain(bl, key);
                    Expr::new(Ty::Int, ExprKind::BitCard(dom))
                } else if sorted_map_dims(&shape).is_some() {
                    self.int_word(bl, 0, *max_card as i64)
                } else {
                    self.frame.restore(mark);
                    return None;
                };
                return Some(eq(card, int_lit(0)));
            }
        }
        self.frame.restore(mark);
        None
    }

    /// `BagToSet(b)` (matches `tlx_eval::bags::bag_to_set`: `DOMAIN b` on a
    /// finite-domain function).
    fn typed_bag_to_set(&mut self, b: &hir::Expr, env: &LEnv, st: &St, mode: expr::SetMode) -> Option<Expr> {
        let mark = self.frame.snapshot();
        let bl = self.expr(b, env, st);
        if let Some(dom) = self.typed_domain_of(bl.clone()) {
            return Some(dom);
        }
        // In extensional set contexts (`SetMode::SetExt`), even a `Dynamic`-witness
        // map has an extensional domain set (empty `<<>>` and `EmptyBag` share `{}`).
        if mode.is_extensional() {
            if let Some(info) = self.map_bag_info(bl.ty) {
                if !info.sorted {
                    return Some(self.map_domain(bl, &info.key));
                }
                if bitset_universe(&info.key).is_none() {
                    let dsid = self.sid(&sorted_map_domain_shape(&info.key, info.max_card));
                    if let Some(dom) = self.bag_domain_as_set(bl, &info, &info.key, dsid) {
                        return Some(dom);
                    }
                }
            }
        }
        self.frame.restore(mark);
        None
    }

    /// `BagIn(e, b)` (`copies == false`) and `CopiesIn(e, b)` (`copies == true`).
    fn typed_bag_in(&mut self, e: &hir::Expr, b: &hir::Expr, copies: bool, env: &LEnv, st: &St) -> Option<Expr> {
        let mark = self.frame.snapshot();
        let bl = self.expr(b, env, st);
        let Some((bl, info)) = self.as_map_bag(bl, None) else {
            self.frame.restore(mark);
            return None;
        };
        let xl = self.expr(e, env, st);
        let Some(key) = self.resolve_bag_key(&info, xl, Some(e), env, st) else {
            self.frame.restore(mark);
            return None;
        };
        let (bs, bb) = self.share(bl);
        let out = if copies { self.copies_in_resolved(bs, &info, key) } else { self.bag_in_resolved(bs, &info, key) };
        let Some(out) = out else {
            self.frame.restore(mark);
            return None;
        };
        Some(let_in(bb, out))
    }

    /// `BagCardinality(b)`: sums `b[k]` over `DOMAIN b`, verifying every
    /// count is `> 0` when `lo <= 0`.
    fn typed_bag_cardinality(&mut self, b: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let mark = self.frame.snapshot();
        let bl = self.expr(b, env, st);
        let Some((bl, info)) = self.as_map_bag(bl, None) else {
            self.frame.restore(mark);
            return None;
        };
        let (bs, bind) = self.share(bl);
        let Some((src, ety)) = self.bag_keys_iter(bs.clone(), &info, true) else {
            self.frame.restore(mark);
            return None;
        };
        let t = self.temp(ety);
        let Some(c) = self.bag_present_count(bs, &info, temp_ref(ety, t)) else {
            self.frame.restore(mark);
            return None;
        };
        let body = if info.range_lo >= 1 {
            c
        } else {
            let (cs, bc) = self.share(c);
            let pos = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, cs.clone(), int_lit(0)));
            let fail = Expr::new(Ty::Int, ExprKind::Fail("value is not a bag".into()));
            let_in(bc, Expr::new(Ty::Int, ExprKind::If(pos, cs, fail)))
        };
        Some(let_in(bind, Expr::new(Ty::Int, ExprKind::Fold { product: false, bind: t, set: src, body })))
    }

    /// `b1 \sqsubseteq b2`: `\A k \in DOMAIN b1 : b1[k] <= CopiesIn(k, b2)`.
    fn typed_sq_subseteq(&mut self, b1: &hir::Expr, b2: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let mark = self.frame.snapshot();
        let Some((l1, i1, l2, i2)) = self.lower_bag_pair(b1, b2, env, st, None) else {
            self.frame.restore(mark);
            return None;
        };
        if !typed::shapes_comparable(&i1.key, &i2.key) {
            self.frame.restore(mark);
            return None;
        }
        let (bs1, bind1) = self.share(l1);
        let (bs2, bind2) = self.share(l2);
        let Some((src, ety)) = self.bag_keys_iter(bs1.clone(), &i1, true) else {
            self.frame.restore(mark);
            return None;
        };
        let t = self.temp(ety);
        let k = temp_ref(ety, t);
        let Some(c1) = self.bag_present_count(bs1, &i1, k.clone()) else {
            self.frame.restore(mark);
            return None;
        };
        let Some(rk2) = self.resolve_bag_key(&i2, k, None, env, st) else {
            self.frame.restore(mark);
            return None;
        };
        let Some(c2) = self.copies_in_resolved(bs2, &i2, rk2) else {
            self.frame.restore(mark);
            return None;
        };
        let le = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, c1, c2));
        let all = Expr::new(Ty::Bool, ExprKind::Forall { bind: t, set: src, body: le });
        Some(let_in(bind2.into_iter().chain(bind1), all))
    }

    // ------------------------------------------------------------------
    // BagsExt: FoldBag(Op, base, B)
    // ------------------------------------------------------------------

    /// `FoldBag(op, base, B)` (BagsExt.java): iterates `k` in exact TLC domain
    /// order and applies `acc = op(acc, k)` `B[k]` times via nested `IterFold`
    /// (`IntRange(1, B[k])`). Rejects non-positive counts (`count <= 0`) with
    /// `Fail` to preserve TLC's exact error message.
    pub(super) fn typed_fold_bag(&mut self, args: &[hir::Expr], env: &LEnv, st: &St, target: Option<ShapeId>) -> Option<Expr> {
        let [op_hir, base_hir, bag_hir] = args else { return None };
        let op = self.op_arg(op_hir, env).ok()?;
        if self.is_literal_op(&op, env) {
            return None;
        }
        let mark = self.frame.snapshot();
        let bl = self.expr(bag_hir, env, st);
        let Some((bl, info)) = self.as_map_bag(bl, None) else {
            self.frame.restore(mark);
            return None;
        };
        let (bs, b_bind) = self.share(bl);
        // Must iterate keys in EXACT TLC domain order (pure = false).
        let Some((keys_src, ety)) = self.bag_keys_iter(bs.clone(), &info, false) else {
            self.frame.restore(mark);
            return None;
        };
        let b_expr = match target {
            Some(sid) => self.expr_into(base_hir, env, st, sid),
            None => self.expr(base_hir, env, st),
        };
        let acc_ty = match target {
            Some(sid) => match self.typing.shape(sid) {
                Shape::Int { .. } => Ty::Int,
                Shape::Bool => Ty::Bool,
                _ => Ty::Enc(sid),
            },
            None => match (b_expr.ty, &*b_expr.kind) {
                (Ty::Int, _) | (Ty::Val, ExprKind::Const(Value::Int(_))) => Ty::Int,
                (Ty::Bool, _) | (Ty::Val, ExprKind::Const(Value::Bool(_))) => Ty::Bool,
                (Ty::Enc(s), _) if matches!(self.typing.shape(s), Shape::Int { .. }) => Ty::Int,
                (Ty::Enc(s), _) if matches!(self.typing.shape(s), Shape::Bool) => Ty::Bool,
                (Ty::Enc(s), _) => {
                    let wide = super::fold::widen_ints(self.typing.shape(s));
                    Ty::Enc(self.sid(&wide))
                }
                _ => {
                    self.frame.restore(mark);
                    return None;
                }
            },
        };
        let fit = |this: &mut Self, x: Expr| -> Option<Expr> {
            match acc_ty {
                Ty::Int => this.as_int(x).ok(),
                Ty::Bool => this.as_bool(x).ok(),
                Ty::Enc(s) => {
                    let c = this.coerce_enc(x, s);
                    (!matches!(&*c.kind, ExprKind::Convert(inner) if inner.ty == Ty::Val)).then_some(c)
                }
                Ty::Val => None,
            }
        };
        let Some(init) = fit(self, b_expr) else {
            self.frame.restore(mark);
            return None;
        };
        let outer_acc = self.temp(acc_ty);
        let key_temp = self.temp(ety);
        let inner_acc = self.temp(acc_ty);
        let rep_temp = self.temp(Ty::Int);
        let Some(count) = self.bag_present_count(bs, &info, temp_ref(ety, key_temp)) else {
            self.frame.restore(mark);
            return None;
        };
        let into = match acc_ty {
            Ty::Enc(s) => Some(s),
            _ => None,
        };
        // FoldBag applies `op(acc, d)` — accumulator first, element second.
        let Some(step_raw) = self.apply_op_lowered(&op, vec![temp_ref(acc_ty, inner_acc), temp_ref(ety, key_temp)], env, st, into) else {
            self.frame.restore(mark);
            return None;
        };
        let Some(step) = fit(self, step_raw) else {
            self.frame.restore(mark);
            return None;
        };
        let (cnt, cnt_bind) = self.share(count);
        let inner = Expr::new(
            acc_ty,
            ExprKind::IterFold {
                acc: inner_acc,
                init: temp_ref(acc_ty, outer_acc),
                bind: rep_temp,
                set: Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), cnt.clone())),
                body: step,
            },
        );
        let outer_body = if info.range_lo >= 1 {
            let_in(cnt_bind, inner)
        } else {
            let pos = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, cnt, int_lit(0)));
            let fail = Expr::new(acc_ty, ExprKind::Fail("value is not a bag".into()));
            let_in(cnt_bind, Expr::new(acc_ty, ExprKind::If(pos, inner, fail)))
        };
        let folded = Expr::new(acc_ty, ExprKind::IterFold { acc: outer_acc, init, bind: key_temp, set: keys_src, body: outer_body });
        let out = match target {
            Some(sid) if folded.ty != Ty::Enc(sid) => self.coerce_enc(folded, sid),
            _ => folded,
        };
        Some(let_in(b_bind, out))
    }
}
