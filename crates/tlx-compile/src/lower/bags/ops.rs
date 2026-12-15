//! Bag-constructing operations (`SetToBag`, `BagCup` / `\oplus`, and `BagDiff`
//! / `\ominus`) over dense and sorted `Shape::Map` encodings.

use tlx_layout::layout::bitset_universe;
use tlx_layout::FcnWitness;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, ExprKind as H};
use tlx_value::plan::Absent;

use super::{BagKey, MapBagInfo};
use crate::lower::sets::is_composite_bitset_elem;
use crate::lower::*;
use crate::types::{map_domain_shape, sorted_map_domain_shape};

/// Maximum literal `SetEnum` size lowered as point updates for `SetToBag` /
/// `B (+) SetToBag({e1, ...})` / `B (-) SetToBag({e1, ...})`.
const MAX_SMALL_BAG_ENUM: usize = 8;

impl Lowerer<'_> {
    /// If `e` (after peeling 0-ary defs / thunks) is `SetToBag({e1, ..., ek})`
    /// with `k <= MAX_SMALL_BAG_ENUM` and `SetToBag` not overridden, return
    /// `(elems, elem_env)`.
    fn peel_set_to_bag_enum(&self, e: &hir::Expr, env: &LEnv) -> Option<(Vec<hir::Expr>, LEnv)> {
        if self.ip.is_builtin_overridden(B::SetToBag) {
            return None;
        }
        let (p, penv) = self.peel(e, env)?;
        let H::Builtin { op: B::SetToBag, args } = &*p.kind else { return None };
        let [s] = args.as_slice() else { return None };
        let (sp, senv) = self.peel(s, &penv)?;
        let H::SetEnum(es) = &*sp.kind else { return None };
        (es.len() <= MAX_SMALL_BAG_ENUM).then(|| (es.clone(), senv))
    }

    /// Standalone `SetToBag(S)` (without a target `Shape::Map`): infers a
    /// `Shape::Map` with range `Int(1..1)` from `S`'s encoded `Shape::Set`.
    pub(super) fn typed_set_to_bag(&mut self, s: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let mark = self.frame.snapshot();
        let sl = self.extensional_set_expr(s, env, st);
        let Some(Shape::Set { elem, max_card, .. }) = self.shape_of(sl.ty).cloned() else {
            self.frame.restore(mark);
            return None;
        };
        if !typed::shapes_comparable(&elem, &elem) {
            self.frame.restore(mark);
            return None;
        }
        let ms = tlx_layout::shape::map_shape((*elem).clone(), Shape::Int { lo: 1, hi: 1 }, max_card, FcnWitness::Enumerated);
        if !matches!(ms, Shape::Map { .. }) {
            self.frame.restore(mark);
            return None;
        }
        let sid = self.sid(&ms);
        let Some(out) = self.build_set_to_bag_from_lowered(sl, sid) else {
            self.frame.restore(mark);
            return None;
        };
        Some(out)
    }

    /// `SetToBag(S)` directly into a target `Shape::Map` `sid`.
    pub(super) fn set_to_bag_into(&mut self, s: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        let info = self.map_bag_info(Ty::Enc(sid))?;
        if !info.is_valid_dest() || !typed::shapes_comparable(&info.key, &info.key) {
            return None;
        }
        let mark = self.frame.snapshot();
        if let Some((sp, senv)) = self.peel(s, env) {
            if let H::SetEnum(es) = &*sp.kind {
                if es.len() <= MAX_SMALL_BAG_ENUM {
                    if let Some(out) = self.set_enum_to_bag_into(es, &senv, st, &info) {
                        return Some(out);
                    }
                    self.frame.restore(mark);
                    return None;
                }
            }
        }
        let sl = if self.constructs(s, env) {
            if !info.sorted {
                let dsid = self.sid(&map_domain_shape(&info.key));
                self.expr_into_mode(s, env, st, dsid, expr::SetMode::SetExt)
            } else if bitset_universe(&info.key).is_none() {
                let dsid = self.sid(&sorted_map_domain_shape(&info.key, info.max_card));
                self.expr_into_mode(s, env, st, dsid, expr::SetMode::SetExt)
            } else {
                self.extensional_set_expr(s, env, st)
            }
        } else {
            self.extensional_set_expr(s, env, st)
        };
        let Some(out) = self.build_set_to_bag_from_lowered(sl, sid) else {
            self.frame.restore(mark);
            return None;
        };
        Some(out)
    }

    /// Build `SetToBag({e1, ..., ek})` directly into `info` via chained puts.
    fn set_enum_to_bag_into(&mut self, es: &[hir::Expr], env: &LEnv, st: &St, info: &MapBagInfo) -> Option<Expr> {
        let insert_w = info.insert_witness();
        let mut acc = self.empty_map_enc(info.sid, insert_w);
        if es.is_empty() {
            return Some(acc);
        }
        let one = self.coerce_enc(int_lit(1), info.range_sid);
        for e in es {
            if !info.sorted {
                let rank = self.map_key_rank_hir(&info.key, e, env, st, false)?;
                let plan = self.typing.map_put_plan(Ty::Enc(info.sid), Absent::Insert, insert_w);
                acc = Expr::new(Ty::Enc(info.sid), ExprKind::MapPut { base: acc, rank, value: one.clone(), plan });
            } else {
                let k_enc = self.sorted_map_key_hir(&info.key, e, env, st);
                let plan = self.typing.sorted_map_put_plan(Ty::Enc(info.sid), Absent::Insert, true, insert_w)?;
                acc = Expr::new(Ty::Enc(info.sid), ExprKind::SortedMapPut { base: acc, key: k_enc, value: one.clone(), plan });
            }
        }
        Some(self.map_card_checked(acc, info))
    }

    /// Build `SetToBag(sl)` into `Shape::Map` `sid` from an already-lowered set
    /// expression `sl`.
    fn build_set_to_bag_from_lowered(&mut self, sl: Expr, sid: ShapeId) -> Option<Expr> {
        let info = self.map_bag_info(Ty::Enc(sid))?;
        if !info.is_valid_dest() || !typed::shapes_comparable(&info.key, &info.key) {
            return None;
        }
        let (src, ety) = self.typed_iter_in(sl, true);
        if !src.is_typed_source() {
            return None;
        }
        let t = self.temp(ety);
        let x = temp_ref(ety, t);
        let one = self.coerce_enc(int_lit(1), info.range_sid);
        let witness = info.insert_witness();
        let out = if !info.sorted {
            let rank = self.map_key_rank(&info.key, x, false)?;
            let built = Expr::new(Ty::Enc(sid), ExprKind::MapBuild { bind: t, set: src, rank, value: one, witness });
            self.map_card_checked(built, &info)
        } else {
            let k_enc = self.sorted_map_coerce_key(&info.key, x);
            Expr::new(Ty::Enc(sid), ExprKind::SortedMapBuild { bind: t, set: src, key: k_enc, value: one, witness })
        };
        Some(out)
    }

    /// Lower two bag operands `(b1, b2)` into encoded `Shape::Map`s (encoding
    /// constants like `EmptyBag` into the sibling's or target's shape when
    /// possible).
    pub(super) fn lower_bag_pair(
        &mut self,
        b1: &hir::Expr,
        b2: &hir::Expr,
        env: &LEnv,
        st: &St,
        target: Option<ShapeId>,
    ) -> Option<(Expr, MapBagInfo, Expr, MapBagInfo)> {
        let lower_one = |this: &mut Self, e: &hir::Expr, hint: Option<ShapeId>| -> Expr {
            match hint {
                Some(sid) if this.constructs(e, env) || this.const_value(e, env).is_some_and(|v| this.const_words(&v, sid).is_some()) => {
                    this.expr_into(e, env, st, sid)
                }
                _ => this.expr(e, env, st),
            }
        };
        let mut l1 = lower_one(self, b1, target);
        let hint2 = target.or_else(|| self.map_bag_info(l1.ty).map(|i| i.sid));
        let mut l2 = lower_one(self, b2, hint2);
        if self.map_bag_info(l1.ty).is_none() {
            if let Some(i2) = self.map_bag_info(l2.ty) {
                if let ExprKind::Const(v) = &*l1.kind {
                    if let Some(cw) = self.const_words(v, i2.sid) {
                        l1 = cw;
                    }
                } else if self.constructs(b1, env) {
                    l1 = self.expr_into(b1, env, st, i2.sid);
                }
            }
        }
        if self.map_bag_info(l2.ty).is_none() {
            if let Some(i1) = self.map_bag_info(l1.ty) {
                if let ExprKind::Const(v) = &*l2.kind {
                    if let Some(cw) = self.const_words(v, i1.sid) {
                        l2 = cw;
                    }
                }
            }
        }
        let (l1, i1) = self.as_map_bag(l1, target)?;
        let (l2, i2) = self.as_map_bag(l2, target.or(Some(i1.sid)))?;
        Some((l1, i1, l2, i2))
    }

    /// Choose destination `Shape::Map` for `b1 (+) b2`.
    fn cup_dest_info(&mut self, i1: &MapBagInfo, i2: &MapBagInfo, target: Option<ShapeId>) -> Option<MapBagInfo> {
        if let Some(sid) = target {
            let info = self.map_bag_info(Ty::Enc(sid))?;
            return info.is_valid_dest().then_some(info);
        }
        let key = if i1.key == i2.key { i1.key.clone() } else { i1.key.join(&i2.key) };
        let hi = i1.range_hi.saturating_add(i2.range_hi).clamp(1, i32::MAX as i64);
        let max_card = i1.max_card.saturating_add(i2.max_card);
        let ms = tlx_layout::shape::map_shape(key, Shape::Int { lo: 1, hi }, max_card, FcnWitness::Enumerated);
        if matches!(ms, Shape::Map { .. }) {
            let sid = self.sid(&ms);
            return self.map_bag_info(Ty::Enc(sid));
        }
        (i1.sid == i2.sid && i1.is_valid_dest()).then(|| i1.clone())
    }

    /// Choose destination `Shape::Map` for `b1 (-) b2`.
    fn diff_dest_info(&mut self, i1: &MapBagInfo, target: Option<ShapeId>) -> Option<MapBagInfo> {
        if let Some(sid) = target {
            let info = self.map_bag_info(Ty::Enc(sid))?;
            return info.is_valid_dest().then_some(info);
        }
        if i1.witness == FcnWitness::Enumerated && i1.range_lo >= 1 {
            return Some(i1.clone());
        }
        let ms =
            tlx_layout::shape::map_shape(i1.key.clone(), Shape::Int { lo: 1, hi: i1.range_hi.max(1) }, i1.max_card, FcnWitness::Enumerated);
        matches!(ms, Shape::Map { .. }).then(|| {
            let sid = self.sid(&ms);
            self.map_bag_info(Ty::Enc(sid))
        })?
    }

    /// Force the trailing dynamic witness word of a `FcnWitness::Dynamic` map
    /// to `1` (`Enumerated`) without changing its entries.
    fn ensure_enum_witness(&mut self, m: Expr, info: &MapBagInfo) -> Option<Expr> {
        if info.witness != FcnWitness::Dynamic {
            return Some(m);
        }
        if !info.sorted {
            return Some(Expr::new(Ty::Enc(info.sid), ExprKind::MapDel { base: m, rank: int_lit(-1), witness: Some(1) }));
        }
        let (ms, bind) = self.share(m);
        let (src, ety) = self.bag_keys_iter(ms.clone(), info, true)?;
        let t = self.temp(ety);
        let k = temp_ref(ety, t);
        let val = self.sorted_map_get(ms, k.clone(), &info.range_shape());
        let built = Expr::new(Ty::Enc(info.sid), ExprKind::SortedMapBuild { bind: t, set: src, key: k, value: val, witness: Some(1) });
        Some(let_in(bind, built))
    }

    /// Lower a single bag operand into `target` if it is a constructor/constant
    /// fitting `target`.
    fn lower_bag_operand(&mut self, bag_hir: &hir::Expr, env: &LEnv, st: &St, target: Option<ShapeId>) -> Expr {
        match target {
            Some(sid)
                if self.constructs(bag_hir, env) || self.const_value(bag_hir, env).is_some_and(|v| self.const_words(&v, sid).is_some()) =>
            {
                self.expr_into(bag_hir, env, st, sid)
            }
            _ => self.expr(bag_hir, env, st),
        }
    }

    /// Point-update fast path for `B (+) SetToBag({e1, ..., ek})` (or commuted
    /// `SetToBag({e1, ..., ek}) (+) B`), deduplicating equal elements in `{e1, ...}`.
    #[allow(clippy::too_many_arguments)]
    fn bag_cup_enum(
        &mut self,
        bag_hir: &hir::Expr,
        elems: &[hir::Expr],
        elem_env: &LEnv,
        env: &LEnv,
        st: &St,
        target: Option<ShapeId>,
    ) -> Option<Expr> {
        let bl = self.lower_bag_operand(bag_hir, env, st, target);
        let (bl, src_info) = self.as_map_bag(bl, target)?;
        let dst = match target {
            Some(sid) => self.map_bag_info(Ty::Enc(sid))?,
            None => {
                let hi = src_info.range_hi.saturating_add(1).clamp(1, i32::MAX as i64);
                let max_card = src_info.max_card.saturating_add(elems.len());
                let ms = tlx_layout::shape::map_shape(src_info.key.clone(), Shape::Int { lo: 1, hi }, max_card, FcnWitness::Enumerated);
                if matches!(ms, Shape::Map { .. }) {
                    let sid = self.sid(&ms);
                    self.map_bag_info(Ty::Enc(sid))?
                } else {
                    src_info.clone()
                }
            }
        };
        if !dst.is_valid_dest() || !typed::shapes_comparable(&dst.key, &dst.key) {
            return None;
        }
        let (bs, b_bind) = self.share(bl);
        let insert_w = dst.insert_witness();
        let mut acc = if bs.ty == Ty::Enc(dst.sid) { bs.clone() } else { self.coerce_enc(bs.clone(), dst.sid) };
        if elems.is_empty() {
            if dst.witness == FcnWitness::Dynamic {
                acc = self.ensure_enum_witness(acc, &dst)?;
            }
            let checked = self.require_valid_bag(bs, &src_info, acc)?;
            return Some(let_in(b_bind, checked));
        }
        let mut keys = Vec::with_capacity(elems.len());
        let mut k_binds = Vec::new();
        for e in elems {
            let k = if !dst.sorted {
                self.map_key_rank_hir(&dst.key, e, elem_env, st, false)?
            } else {
                self.sorted_map_key_hir(&dst.key, e, elem_env, st)
            };
            let (ks, kb) = self.share(k);
            k_binds.extend(kb);
            keys.push(ks);
        }
        for (i, k) in keys.iter().enumerate() {
            let (cur, cb) = self.share(acc);
            let step = if !dst.sorted {
                let dom = self.map_domain(cur.clone(), &dst.key);
                let present = Expr::new(Ty::Bool, ExprKind::BitMember { set: dom, rank: k.clone() });
                let old = self.dense_bag_get_int(cur.clone(), k.clone(), &dst)?;
                let inc = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, old, int_lit(1)));
                let cnt = Expr::new(Ty::Int, ExprKind::If(present, inc, int_lit(1)));
                let val = self.coerce_enc(cnt, dst.range_sid);
                let plan = self.typing.map_put_plan(Ty::Enc(dst.sid), Absent::Insert, insert_w);
                Expr::new(Ty::Enc(dst.sid), ExprKind::MapPut { base: cur.clone(), rank: k.clone(), value: val, plan })
            } else {
                let present = Expr::new(Ty::Bool, ExprKind::SortedMapMember { base: cur.clone(), key: k.clone() });
                let old = self.sorted_bag_get_int(cur.clone(), k.clone(), &dst)?;
                let inc = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, old, int_lit(1)));
                let cnt = Expr::new(Ty::Int, ExprKind::If(present, inc, int_lit(1)));
                let val = self.coerce_enc(cnt, dst.range_sid);
                let plan = self.typing.sorted_map_put_plan(Ty::Enc(dst.sid), Absent::Insert, true, insert_w)?;
                Expr::new(Ty::Enc(dst.sid), ExprKind::SortedMapPut { base: cur.clone(), key: k.clone(), value: val, plan })
            };
            let next = if i == 0 {
                step
            } else {
                let dup = or(keys[..i].iter().map(|prev| eq(k.clone(), prev.clone())).collect());
                Expr::new(Ty::Enc(dst.sid), ExprKind::If(dup, cur, step))
            };
            acc = let_in(cb, next);
        }
        let acc = self.map_card_checked(acc, &dst);
        let checked = self.require_valid_bag(bs, &src_info, acc)?;
        Some(let_in(k_binds.into_iter().rev().chain(b_bind), checked))
    }

    /// `b1 (+) b2` (`\oplus`).
    pub(super) fn lower_bag_cup(&mut self, b1: &hir::Expr, b2: &hir::Expr, env: &LEnv, st: &St, target: Option<ShapeId>) -> Option<Expr> {
        if let Some((es, eenv)) = self.peel_set_to_bag_enum(b2, env) {
            let mark = self.frame.snapshot();
            if let Some(out) = self.bag_cup_enum(b1, &es, &eenv, env, st, target) {
                return Some(out);
            }
            self.frame.restore(mark);
        }
        if let Some((es, eenv)) = self.peel_set_to_bag_enum(b1, env) {
            let mark = self.frame.snapshot();
            if let Some(out) = self.bag_cup_enum(b2, &es, &eenv, env, st, target) {
                return Some(out);
            }
            self.frame.restore(mark);
        }
        let mark = self.frame.snapshot();
        let Some((l1, i1, l2, i2)) = self.lower_bag_pair(b1, b2, env, st, target) else {
            self.frame.restore(mark);
            return None;
        };
        let Some(dst) = self.cup_dest_info(&i1, &i2, target) else {
            self.frame.restore(mark);
            return None;
        };
        if !typed::shapes_comparable(&i1.key, &i2.key) || !typed::shapes_comparable(&dst.key, &dst.key) {
            self.frame.restore(mark);
            return None;
        }
        let Some(out) = self.bag_cup_maps(l1, &i1, l2, &i2, &dst, env, st) else {
            self.frame.restore(mark);
            return None;
        };
        Some(out)
    }

    /// Combine two encoded `Shape::Map` bags `l1`, `l2` into `dst` via union
    /// domain + `MapBuild` / `SortedMapBuild`.
    #[allow(clippy::too_many_arguments)]
    fn bag_cup_maps(
        &mut self,
        l1: Expr,
        i1: &MapBagInfo,
        l2: Expr,
        i2: &MapBagInfo,
        dst: &MapBagInfo,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let (bs1, bind1) = self.share(l1);
        let (bs2, bind2) = self.share(l2);
        let bits = bitset_universe(&dst.key).is_some();
        if bits && is_composite_bitset_elem(&dst.key) {
            return None;
        }
        let dom_sid = if bits { self.sid(&map_domain_shape(&dst.key)) } else { self.sid(&sorted_map_domain_shape(&dst.key, dst.max_card)) };
        let d1 = self.map_domain_into_set(bs1.clone(), &dst.key, dom_sid)?;
        let d2 = self.map_domain_into_set(bs2.clone(), &dst.key, dom_sid)?;
        let dom_union = if bits {
            Expr::new(Ty::Enc(dom_sid), ExprKind::BitSetOp(SetOp::Union, d1, d2))
        } else {
            let ksid = self.sid(&dst.key);
            let kw = self.words(ksid);
            Expr::new(
                Ty::Enc(dom_sid),
                ExprKind::SortedOp { op: SetOp::Union, a: d1, b: d2, elem_words: kw, max_card: dst.max_card as u32 },
            )
        };
        let (src, ety) = self.typed_iter_in(dom_union, true);
        if !src.is_typed_source() {
            return None;
        }
        let t = self.temp(ety);
        let k = temp_ref(ety, t);
        let rk1 = self.resolve_bag_key(i1, k.clone(), None, env, st)?;
        let rk2 = self.resolve_bag_key(i2, k.clone(), None, env, st)?;
        let c1 = self.copies_in_resolved(bs1.clone(), i1, rk1)?;
        let c2 = self.copies_in_resolved(bs2.clone(), i2, rk2)?;
        let sum = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, c1, c2));
        let val_enc = self.coerce_enc(sum, dst.range_sid);
        let witness = dst.insert_witness();
        let built = if !dst.sorted {
            let rank = self.map_key_rank(&dst.key, k, false)?;
            let m = Expr::new(Ty::Enc(dst.sid), ExprKind::MapBuild { bind: t, set: src, rank, value: val_enc, witness });
            self.map_card_checked(m, dst)
        } else {
            let k_enc = self.sorted_map_coerce_key(&dst.key, k);
            Expr::new(Ty::Enc(dst.sid), ExprKind::SortedMapBuild { bind: t, set: src, key: k_enc, value: val_enc, witness })
        };
        let built = self.require_valid_bag(bs2, i2, built)?;
        let built = self.require_valid_bag(bs1, i1, built)?;
        Some(let_in(bind2.into_iter().chain(bind1), built))
    }

    /// Decrement one resolved key `key` by 1 in `cur` (removing it when count
    /// reaches 0, and preserving `Enumerated` witness on `Dynamic` maps).
    fn bag_diff_step(&mut self, cur: Expr, key: &BagKey, dst: &MapBagInfo) -> Option<Expr> {
        let insert_w = dst.insert_witness();
        match key {
            BagKey::Absent { pre } => {
                let out = if dst.witness == FcnWitness::Dynamic { self.ensure_enum_witness(cur, dst)? } else { cur };
                Some(let_in(pre.clone(), out))
            }
            BagKey::DenseRank(r) => {
                let dom = self.map_domain(cur.clone(), &dst.key);
                let present = Expr::new(Ty::Bool, ExprKind::BitMember { set: dom, rank: r.clone() });
                let old = self.dense_bag_get_int(cur.clone(), r.clone(), dst)?;
                let rem = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, old, int_lit(1)));
                let (rem, br) = self.share(rem);
                let keep = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, rem.clone(), int_lit(0)));
                let val = self.coerce_enc(rem, dst.range_sid);
                let plan = self.typing.map_put_plan(Ty::Enc(dst.sid), Absent::Insert, insert_w);
                let put = Expr::new(Ty::Enc(dst.sid), ExprKind::MapPut { base: cur.clone(), rank: r.clone(), value: val, plan });
                let del = Expr::new(Ty::Enc(dst.sid), ExprKind::MapDel { base: cur.clone(), rank: r.clone(), witness: insert_w });
                let upd = let_in(br, Expr::new(Ty::Enc(dst.sid), ExprKind::If(keep, put, del.clone())));
                let absent_branch = if dst.witness == FcnWitness::Dynamic { del } else { cur };
                Some(Expr::new(Ty::Enc(dst.sid), ExprKind::If(present, upd, absent_branch)))
            }
            BagKey::Sorted { pre, guard, key } => {
                // `pre` was already hoisted into `k_binds` by `bag_diff_enum`;
                // if a caller leaves `pre` present, bind it here before `guard`.
                let (k, bk) = self.share(key.clone());
                let present = Expr::new(Ty::Bool, ExprKind::SortedMapMember { base: cur.clone(), key: k.clone() });
                let old = self.sorted_bag_get_int(cur.clone(), k.clone(), dst)?;
                let rem = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, old, int_lit(1)));
                let (rem, br) = self.share(rem);
                let keep = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, rem.clone(), int_lit(0)));
                let val = self.coerce_enc(rem, dst.range_sid);
                let plan = self.typing.sorted_map_put_plan(Ty::Enc(dst.sid), Absent::Insert, true, insert_w)?;
                let put = Expr::new(Ty::Enc(dst.sid), ExprKind::SortedMapPut { base: cur.clone(), key: k.clone(), value: val, plan });
                let del = Expr::new(Ty::Enc(dst.sid), ExprKind::SortedMapDel { base: cur.clone(), key: k, witness: insert_w });
                let upd = let_in(br, Expr::new(Ty::Enc(dst.sid), ExprKind::If(keep, put, del.clone())));
                let absent_branch = if dst.witness == FcnWitness::Dynamic { self.ensure_enum_witness(cur, dst)? } else { cur };
                let inner = let_in(bk, Expr::new(Ty::Enc(dst.sid), ExprKind::If(present, upd, absent_branch.clone())));
                let guarded = match guard {
                    Some(g) => Expr::new(Ty::Enc(dst.sid), ExprKind::If(g.clone(), inner, absent_branch)),
                    None => inner,
                };
                Some(let_in(pre.clone(), guarded))
            }
        }
    }

    /// Point-decrement fast path for `B (-) SetToBag({e1, ..., ek})`,
    /// deduplicating equal elements in `{e1, ..., ek}`.
    #[allow(clippy::too_many_arguments)]
    fn bag_diff_enum(
        &mut self,
        bag_hir: &hir::Expr,
        elems: &[hir::Expr],
        elem_env: &LEnv,
        env: &LEnv,
        st: &St,
        target: Option<ShapeId>,
    ) -> Option<Expr> {
        let bl = self.lower_bag_operand(bag_hir, env, st, target);
        let (bl, src_info) = self.as_map_bag(bl, target)?;
        let dst = self.diff_dest_info(&src_info, target)?;
        if !dst.is_valid_dest() || !typed::shapes_comparable(&dst.key, &dst.key) {
            return None;
        }
        let (bs, b_bind) = self.share(bl);
        let mut acc = if bs.ty == Ty::Enc(dst.sid) { bs.clone() } else { self.coerce_enc(bs.clone(), dst.sid) };
        if elems.is_empty() {
            if dst.witness == FcnWitness::Dynamic {
                acc = self.ensure_enum_witness(acc, &dst)?;
            }
            let checked = self.require_valid_bag(bs, &src_info, acc)?;
            return Some(let_in(b_bind, checked));
        }
        let mut keys: Vec<BagKey> = Vec::with_capacity(elems.len());
        let mut elem_shapes: Vec<Shape> = Vec::with_capacity(elems.len());
        let mut k_binds = Vec::new();
        for e in elems {
            let xl = self.expr(e, elem_env, st);
            // `SetToBag({e1, ..., ek})` normalizes the set literal before
            // taking the bag difference, so every pair of elements must be
            // comparable even when each is individually comparable with
            // `dst.key` (e.g. an untyped-model-value bag key).
            if elems.len() > 1 {
                let es = match &*xl.kind {
                    ExprKind::Const(v) => Shape::of(&v.normalize().ok()?),
                    _ => self.key_expr_shape(&xl).or_else(|| self.constructs(e, elem_env).then(|| dst.key.clone()))?,
                };
                if elem_shapes.iter().any(|prev| !typed::shapes_comparable(prev, &es)) {
                    return None;
                }
                elem_shapes.push(es);
            }
            let rk = match self.resolve_bag_key(&dst, xl, Some(e), elem_env, st)? {
                BagKey::Absent { pre } => {
                    k_binds.extend(pre);
                    BagKey::Absent { pre: None }
                }
                BagKey::DenseRank(r) => {
                    let (rs, rb) = self.share(r);
                    k_binds.extend(rb);
                    BagKey::DenseRank(rs)
                }
                BagKey::Sorted { pre, guard, key } => {
                    // Hoist `pre` (unguarded) and `guard` up front; only hoist
                    // `key` when unguarded so guarded coercions never execute
                    // when `guard` is false.
                    k_binds.extend(pre);
                    match guard {
                        Some(g) => {
                            let (gs, gb) = self.share(g);
                            k_binds.extend(gb);
                            BagKey::Sorted { pre: None, guard: Some(gs), key }
                        }
                        None => {
                            let (ks, kb) = self.share(key);
                            k_binds.extend(kb);
                            BagKey::Sorted { pre: None, guard: None, key: ks }
                        }
                    }
                }
            };
            keys.push(rk);
        }
        for i in 0..keys.len() {
            let (cur, cb) = self.share(acc);
            let step = self.bag_diff_step(cur.clone(), &keys[i], &dst)?;
            let dups: Vec<Expr> = keys[..i]
                .iter()
                .filter_map(|prev| match (&keys[i], prev) {
                    (BagKey::DenseRank(a), BagKey::DenseRank(b)) => Some(eq(a.clone(), b.clone())),
                    (BagKey::Sorted { key: a, guard: ga, .. }, BagKey::Sorted { key: b, guard: gb, .. }) => {
                        let mut parts = Vec::new();
                        if let Some(g) = ga {
                            parts.push(g.clone());
                        }
                        if let Some(g) = gb {
                            parts.push(g.clone());
                        }
                        parts.push(eq(a.clone(), b.clone()));
                        Some(and_all(parts))
                    }
                    _ => None,
                })
                .collect();
            let next = if dups.is_empty() { step } else { Expr::new(Ty::Enc(dst.sid), ExprKind::If(or(dups), cur, step)) };
            acc = let_in(cb, next);
        }
        let checked = self.require_valid_bag(bs, &src_info, acc)?;
        Some(let_in(k_binds.into_iter().rev().chain(b_bind), checked))
    }

    /// `b1 (-) b2` (`\ominus`).
    pub(super) fn lower_bag_diff(&mut self, b1: &hir::Expr, b2: &hir::Expr, env: &LEnv, st: &St, target: Option<ShapeId>) -> Option<Expr> {
        if let Some((es, eenv)) = self.peel_set_to_bag_enum(b2, env) {
            let mark = self.frame.snapshot();
            if let Some(out) = self.bag_diff_enum(b1, &es, &eenv, env, st, target) {
                return Some(out);
            }
            self.frame.restore(mark);
        }
        let mark = self.frame.snapshot();
        let Some((l1, i1, l2, i2)) = self.lower_bag_pair(b1, b2, env, st, target) else {
            self.frame.restore(mark);
            return None;
        };
        let Some(dst) = self.diff_dest_info(&i1, target) else {
            self.frame.restore(mark);
            return None;
        };
        if !typed::shapes_comparable(&i1.key, &i2.key) || !typed::shapes_comparable(&dst.key, &dst.key) {
            self.frame.restore(mark);
            return None;
        }
        let Some(out) = self.bag_diff_maps(l1, &i1, l2, &i2, &dst, env, st) else {
            self.frame.restore(mark);
            return None;
        };
        Some(out)
    }

    /// Compute `l1 (-) l2` into `dst` by filtering `DOMAIN l1` to keys with
    /// positive remaining count (`MapSet`) then populating `dst` (`MapBuild` /
    /// `SortedMapBuild`).
    #[allow(clippy::too_many_arguments)]
    fn bag_diff_maps(
        &mut self,
        l1: Expr,
        i1: &MapBagInfo,
        l2: Expr,
        i2: &MapBagInfo,
        dst: &MapBagInfo,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let (bs1, bind1) = self.share(l1);
        let (bs2, bind2) = self.share(l2);
        let bits1 = bitset_universe(&i1.key).is_some();
        if bits1 && is_composite_bitset_elem(&i1.key) {
            return None;
        }
        let dom1_sid = if bits1 { self.sid(&map_domain_shape(&i1.key)) } else { self.sid(&sorted_map_domain_shape(&i1.key, i1.max_card)) };
        // Step 1: kept_dom = { k \in DOMAIN bs1 : bs1[k] - CopiesIn(k, bs2) > 0 }.
        let (src1, ety1) = self.bag_keys_iter(bs1.clone(), i1, true)?;
        let t1 = self.temp(ety1);
        let k1 = temp_ref(ety1, t1);
        let c1_a = self.bag_present_count(bs1.clone(), i1, k1.clone())?;
        let rk2_a = self.resolve_bag_key(i2, k1.clone(), None, env, st)?;
        let c2_a = self.copies_in_resolved(bs2.clone(), i2, rk2_a)?;
        let rem_a = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, c1_a, c2_a));
        let cond = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, rem_a, int_lit(0)));
        let elem = if bits1 { self.map_key_rank(&i1.key, k1, false)? } else { k1 };
        let kept_dom = Expr::new(Ty::Enc(dom1_sid), ExprKind::MapSet { bind: t1, set: src1, elem, cond: Some(cond) });
        // Step 2: build dst over kept_dom with value bs1[k] - CopiesIn(k, bs2).
        let (src2, ety2) = self.typed_iter_in(kept_dom, true);
        if !src2.is_typed_source() {
            return None;
        }
        let t2 = self.temp(ety2);
        let k2 = temp_ref(ety2, t2);
        let c1_b = self.bag_present_count(bs1.clone(), i1, k2.clone())?;
        let rk2_b = self.resolve_bag_key(i2, k2.clone(), None, env, st)?;
        let c2_b = self.copies_in_resolved(bs2.clone(), i2, rk2_b)?;
        let rem_b = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, c1_b, c2_b));
        let val_enc = self.coerce_enc(rem_b, dst.range_sid);
        let witness = dst.insert_witness();
        let built = if !dst.sorted {
            let rank = self.map_key_rank(&dst.key, k2, false)?;
            let m = Expr::new(Ty::Enc(dst.sid), ExprKind::MapBuild { bind: t2, set: src2, rank, value: val_enc, witness });
            self.map_card_checked(m, dst)
        } else {
            let k_enc = self.sorted_map_coerce_key(&dst.key, k2);
            Expr::new(Ty::Enc(dst.sid), ExprKind::SortedMapBuild { bind: t2, set: src2, key: k_enc, value: val_enc, witness })
        };
        let built = self.require_valid_bag(bs2, i2, built)?;
        let built = self.require_valid_bag(bs1, i1, built)?;
        Some(let_in(bind2.into_iter().chain(bind1), built))
    }
}
