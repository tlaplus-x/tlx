//! Expression capability and mixed-region planning for [`super::build::Planner`].

use tlx_layout::layout::{self, bitset_universe, MapDims};
use tlx_layout::Shape;

use super::build::{check_unrank, no, Planner, Unsupported, R};
use super::site;
use crate::enc::mixed::RegionCtx;
use crate::ir::encoding::union_loc_desc;
use crate::ir::*;
use crate::types::scalar_arm;

impl Planner<'_> {
    pub(super) fn bool_expr(&mut self, e: &Expr) -> R<()> {
        match e.ty {
            Ty::Bool => self.expr(e),
            _ => no("non-boolean condition"),
        }
    }

    pub(super) fn int_expr(&mut self, e: &Expr) -> R<()> {
        match e.ty {
            Ty::Int => self.expr(e),
            _ => no("non-integer operand"),
        }
    }

    pub(super) fn encoded(&mut self, e: &Expr, sid: ShapeId) -> R<()> {
        if e.ty == Ty::Enc(sid) {
            return self.expr(e);
        }
        match (e.ty, self.ty.shape(sid).clone()) {
            (Ty::Int, Shape::Int { .. }) | (Ty::Bool, Shape::Bool) => {
                self.expr(e)?;
                self.buf(1)
            }
            (Ty::Int | Ty::Bool, Shape::Union(arms)) if scalar_arm(&arms, e.ty).is_some() => {
                self.expr(e)?;
                self.buf(self.words(sid))
            }
            _ if self.mixing => self.region_at(&Expr::new(Ty::Enc(sid), ExprKind::Convert(e.clone())), site(e, true)),
            (t, s) => no(format!("representation change {t:?} -> {s:?}")),
        }
    }

    pub(super) fn slot_or(&mut self, arg: &Expr, map: &IndexMap) -> R<()> {
        match map {
            IndexMap::IntRange { .. } => self.int_expr(arg),
            IndexMap::Table(_) => {
                let Ty::Enc(_) = arg.ty else { return no("boxed function argument") };
                self.expr(arg)
            }
        }
    }

    pub(super) fn expr(&mut self, e: &Expr) -> R<()> {
        if !self.mixing {
            return self.expr_native(e);
        }
        if self.force_now(e) {
            return self.region_at(e, site(e, false));
        }
        let snap = self.snapshot();
        match self.expr_native(e) {
            Ok(()) => Ok(()),
            Err(err) => {
                self.rollback(snap);
                self.region_at(e, site(e, false)).map_err(|_| err)
            }
        }
    }

    fn expr_native(&mut self, e: &Expr) -> R<()> {
        if self.mixing && e.has_boxed_operand() {
            return no("boxed operand");
        }
        if let (true, Ty::Enc(sid)) = (crate::inplace::is_update(e), e.ty) {
            let p = crate::inplace::plan(e, self.ty);
            if !p.is_copy() {
                let snap = self.snapshot();
                if self.buf(self.words(sid)).is_ok() && self.plan_into(&p).is_ok() {
                    return Ok(());
                }
                self.rollback(snap);
            }
        }
        match &*e.kind {
            ExprKind::Const(v) => match (e.ty, v) {
                (Ty::Bool, tlx_value::Value::Bool(_)) | (Ty::Int, tlx_value::Value::Int(_)) => Ok(()),
                (Ty::Enc(sid), v) => {
                    let nw = self.words(sid);
                    if nw.checked_mul(8).is_none_or(|b| b > crate::MAX_NATIVE_STACK_BYTES) {
                        return no("native constant exceeds stack budget");
                    }
                    let mut w = vec![0u64; nw];
                    layout::encode(self.ty.shape(sid), v, &mut w).map_err(|_| Unsupported("constant outside its shape".into()))
                }
                _ => no("boxed constant"),
            },
            ExprKind::ConstWords(_) => Ok(()),
            ExprKind::ConstElems { .. }
            | ExprKind::IntRange(..)
            | ExprKind::Subsets { .. }
            | ExprKind::OrderedSet { .. }
            | ExprKind::SortedMapKeys { .. } => no("iteration source outside iteration"),
            ExprKind::Call { func, args } => {
                if !self.fn_native.get(*func as usize).copied().unwrap_or(false) {
                    return no("call of a function that is not native");
                }
                for a in args {
                    self.c_ty(a.ty)?;
                    self.expr(a)?;
                }
                match e.ty {
                    Ty::Bool | Ty::Int => Ok(()),
                    Ty::Enc(sid) => self.buf(self.words(sid)),
                    Ty::Val => no("boxed call"),
                }
            }
            ExprKind::Fail(_) => match e.ty {
                Ty::Bool | Ty::Int | Ty::Enc(_) => Ok(()),
                Ty::Val if self.mixing => Ok(()),
                Ty::Val => no("boxed failure"),
            },
            ExprKind::Var(i) | ExprKind::NextVar(i) => {
                let Ty::Enc(_) = e.ty else { return no("boxed variable read") };
                match self.ty.var_loc(*i as usize) {
                    FieldLoc::Words(_) => Ok(()),
                    FieldLoc::Bits(_) => self.buf(1),
                }
            }
            ExprKind::Temp(t) => self.c_ty(self.temps[*t as usize]),
            ExprKind::Not(x) => self.bool_expr(x),
            ExprKind::And(xs) | ExprKind::Or(xs) => xs.iter().try_for_each(|x| self.bool_expr(x)),
            ExprKind::BoolLut { inputs, .. } => inputs.iter().try_for_each(|x| self.bool_expr(x)),
            ExprKind::If(c, t, f) => {
                if t.ty != f.ty {
                    return no("conditional with mixed representations");
                }
                self.c_ty(t.ty)?;
                self.bool_expr(c)?;
                self.expr(t)?;
                self.expr(f)
            }
            ExprKind::IntBin(_, a, b) | ExprKind::IntCmp(_, a, b) => {
                self.int_expr(a)?;
                self.int_expr(b)
            }
            ExprKind::Neg(a) => self.int_expr(a),
            ExprKind::Eq(a, b) => match (a.ty, b.ty) {
                (Ty::Enc(x), Ty::Enc(y)) if x == y => {
                    self.expr(a)?;
                    self.expr(b)
                }
                (Ty::Int, Ty::Int) | (Ty::Bool, Ty::Bool) => {
                    self.expr(a)?;
                    self.expr(b)
                }
                _ => no("boxed equality"),
            },
            ExprKind::Convert(x) => self.expr_convert(x, e.ty),
            ExprKind::Enabled(s) => {
                if self.mixing && self.rctx == RegionCtx::Init {
                    return no("ENABLED in Init");
                }
                let saved_en = std::mem::replace(&mut self.in_enabled, true);
                let assigned = std::mem::replace(&mut self.assigned, vec![false; self.ty.layout.vars.len()]);
                let r = self.stmt(s);
                self.in_enabled = saved_en;
                self.assigned = assigned;
                r?;
                self.charge_stack_words(self.ty.layout.words.max(1))
            }
            ExprKind::Exists { bind, set, body } | ExprKind::Forall { bind, set, body } => {
                self.loop_start(set)?;
                self.bool_expr(body)?;
                self.foreach(*bind, set, None)
            }
            ExprKind::Choose { bind, set, body } => {
                if !matches!(e.ty, Ty::Int | Ty::Bool) {
                    self.result_buf(e.ty, "boxed CHOOSE")?;
                }
                self.loop_start(set)?;
                self.bool_expr(body)?;
                self.foreach(*bind, set, None)
            }
            ExprKind::Let { value, body, .. } => {
                self.c_ty(value.ty)?;
                self.expr(value)?;
                self.expr(body)
            }
            ExprKind::Apply(..) | ExprKind::ValField(..) | ExprKind::Tuple(_) | ExprKind::ValOp { .. } | ExprKind::Interp { .. } => {
                no("boxed operation")
            }
            ExprKind::RefOp { op, args } => self.ref_op(e, op, args),
            ExprKind::RefElems(_) => no("iteration source used as a value"),
            _ => self.expr_encoded(e),
        }
    }

    fn expr_encoded(&mut self, e: &Expr) -> R<()> {
        match &*e.kind {
            ExprKind::Slice { .. }
            | ExprKind::Index { .. }
            | ExprKind::ExceptAt { .. }
            | ExprKind::ExceptIndex { .. }
            | ExprKind::Filter { .. }
            | ExprKind::MapSet { .. }
            | ExprKind::Fold { .. }
            | ExprKind::IterFold { .. }
            | ExprKind::UnionFold { .. }
            | ExprKind::Collect { .. }
            | ExprKind::SeqLen(_)
            | ExprKind::SeqIndex { .. }
            | ExprKind::SeqTail { .. }
            | ExprKind::SeqSub { .. }
            | ExprKind::SeqFilter { .. }
            | ExprKind::SeqConcat { .. }
            | ExprKind::SeqAppend { .. } => self.expr_seq(e),
            ExprKind::MapGet { .. }
            | ExprKind::MapPut { .. }
            | ExprKind::MapBuild { .. }
            | ExprKind::MapMerge(..)
            | ExprKind::MapDel { .. }
            | ExprKind::SortedMapGet { .. }
            | ExprKind::SortedMapMember { .. }
            | ExprKind::SortedMapPut { .. }
            | ExprKind::SortedMapDel { .. }
            | ExprKind::SortedMapBuild { .. }
            | ExprKind::SortedMapMerge(..)
            | ExprKind::SortedMapDom(_) => self.expr_map(e),
            ExprKind::BitMember { .. }
            | ExprKind::BitSetOp(..)
            | ExprKind::BitCard(..)
            | ExprKind::Rank(..)
            | ExprKind::Concat(..)
            | ExprKind::Pack { .. }
            | ExprKind::BitSet(..)
            | ExprKind::UnionField { .. }
            | ExprKind::UnionFieldInt { .. }
            | ExprKind::SortedMember { .. }
            | ExprKind::Recode { .. }
            | ExprKind::RankUnion { .. }
            | ExprKind::Lookup { .. }
            | ExprKind::RankFlat { .. }
            | ExprKind::SortedInsert { .. }
            | ExprKind::SortedOp { .. } => self.expr_set(e),
            _ => unreachable!("not an encoded-value expression"),
        }
    }

    fn expr_convert(&mut self, x: &Expr, to: Ty) -> R<()> {
        match (x.ty, to) {
            (Ty::Enc(sid), Ty::Int) => match self.ty.shape(sid) {
                Shape::Int { .. } => {
                    if self.is_packed_var(x) {
                        Ok(())
                    } else {
                        self.expr(x)
                    }
                }
                Shape::Dyn => self.expr(x),
                _ => no("conversion to integer"),
            },
            (Ty::Enc(sid), Ty::Bool) => match self.ty.shape(sid) {
                Shape::Bool => {
                    if self.is_packed_var(x) {
                        Ok(())
                    } else {
                        self.expr(x)
                    }
                }
                Shape::Dyn => self.expr(x),
                _ => no("conversion to boolean"),
            },
            (_, Ty::Enc(sid)) => self.encoded(x, sid),
            (f, t) => no(format!("conversion {f:?} -> {t:?}")),
        }
    }

    fn expr_seq(&mut self, e: &Expr) -> R<()> {
        match &*e.kind {
            ExprKind::Slice { base, loc } => {
                self.expr(base)?;
                if matches!(loc, FieldLoc::Bits(_)) {
                    self.buf(1)?;
                }
                Ok(())
            }
            ExprKind::Index { base, arg, map, slot } => {
                self.expr(base)?;
                self.slot_or(arg, map)?;
                if matches!(slot, SlotLayout::Bits { .. }) {
                    self.buf(1)?;
                }
                Ok(())
            }
            ExprKind::ExceptAt { base, value, .. } => {
                let Ty::Enc(bsid) = e.ty else { return no("boxed EXCEPT") };
                let Ty::Enc(_) = value.ty else { return no("boxed EXCEPT value") };
                self.buf(self.words(bsid))?;
                self.expr(base)?;
                self.expr(value)
            }
            ExprKind::ExceptIndex { base, arg, map, value, .. } => {
                self.result_buf(e.ty, "boxed EXCEPT")?;
                self.expr(base)?;
                self.slot_or(arg, map)?;
                self.expr(value)
            }
            ExprKind::SeqLen(x) => self.expr(x),
            ExprKind::Filter { set, pred, .. } => {
                let Ty::Enc(sid) = e.ty else { return no("boxed filter") };
                let Shape::Set { elem, .. } = self.ty.shape(sid).clone() else { return no("filter over a non-set") };
                self.buf(self.words(sid))?;
                self.bool_expr(pred)?;
                self.expr(set)?;
                if bitset_universe(&elem).is_some() {
                    let kk = check_unrank(self.ty, &elem, &mut self.stack).map_err(Unsupported)?;
                    self.charge_stack_words(kk)?;
                } else {
                    self.find_sid(&elem)?;
                }
                Ok(())
            }
            ExprKind::MapSet { bind, set, elem, cond } => {
                let Ty::Enc(sid) = e.ty else { return no("boxed set") };
                let Shape::Set { elem: es, .. } = self.ty.shape(sid).clone() else { return no("map into a non-set") };
                self.buf(self.words(sid))?;
                self.loop_start(set)?;
                if bitset_universe(&es).is_some() {
                    self.int_expr(elem)?;
                } else {
                    self.expr(elem)?;
                    self.find_sid(&es)?;
                }
                if let Some(c) = cond {
                    self.bool_expr(c)?;
                }
                self.foreach(*bind, set, None)
            }
            ExprKind::Fold { bind, set, body, .. } => {
                self.loop_start(set)?;
                self.int_expr(body)?;
                self.foreach(*bind, set, None)
            }
            ExprKind::IterFold { init, bind, set, body, .. } => match e.ty {
                Ty::Bool | Ty::Int => {
                    self.expr(init)?;
                    self.loop_start(set)?;
                    self.expr(body)?;
                    self.foreach(*bind, set, None)
                }
                Ty::Enc(sid) => {
                    self.buf(self.words(sid))?;
                    self.expr(init)?;
                    self.loop_start(set)?;
                    self.expr(body)?;
                    self.foreach(*bind, set, None)
                }
                Ty::Val => no("boxed IterFold"),
            },
            ExprKind::UnionFold { bind, set, body } => {
                let Ty::Enc(sid) = e.ty else { return no("boxed union") };
                self.buf(self.words(sid))?;
                self.loop_start(set)?;
                self.expr(body)?;
                self.foreach(*bind, set, None)
            }
            ExprKind::Collect { bind, set, elem } => {
                let Ty::Enc(sid) = e.ty else { return no("boxed sequence") };
                let Shape::Seq { .. } = self.ty.shape(sid) else { return no("collect into a non-sequence") };
                self.buf(self.words(sid))?;
                self.loop_start(set)?;
                self.expr(elem)?;
                self.foreach(*bind, set, None)
            }
            ExprKind::SeqIndex { base, arg, slot } => {
                self.expr(base)?;
                self.int_expr(arg)?;
                if matches!(slot, SlotLayout::Bits { .. }) {
                    self.buf(1)?;
                }
                Ok(())
            }
            ExprKind::SeqTail { base, .. } => {
                self.result_buf(e.ty, "boxed sequence")?;
                self.expr(base)
            }
            ExprKind::SeqSub { base, lo, hi, .. } => {
                self.result_buf(e.ty, "boxed sequence")?;
                self.expr(base)?;
                self.int_expr(lo)?;
                self.int_expr(hi)
            }
            ExprKind::SeqFilter { seq, pred, slot, .. } => {
                self.result_buf(e.ty, "boxed sequence")?;
                self.expr(seq)?;
                self.bool_expr(pred)?;
                if matches!(slot, SlotLayout::Bits { .. }) {
                    self.charge_stack_words(1)?;
                }
                Ok(())
            }
            ExprKind::SeqConcat { a, b, .. } => {
                self.result_buf(e.ty, "boxed sequence")?;
                self.expr(a)?;
                self.expr(b)
            }
            ExprKind::SeqAppend { base, value, .. } => {
                self.result_buf(e.ty, "boxed sequence")?;
                self.expr(base)?;
                self.expr(value)
            }
            _ => unreachable!("not a sequence/value expression"),
        }
    }

    fn expr_map(&mut self, e: &Expr) -> R<()> {
        match &*e.kind {
            ExprKind::MapGet { base, rank } => {
                let MapDims { slot, .. } = self.map_dims(base.ty)?;
                self.expr(base)?;
                self.int_expr(rank)?;
                if matches!(slot, SlotLayout::Bits { .. }) {
                    self.buf(1)?;
                }
                Ok(())
            }
            ExprKind::MapPut { base, rank, value, .. } => {
                let Ty::Enc(rsid) = value.ty else { return no("boxed map entry") };
                self.map_dims(e.ty)?;
                self.result_buf(e.ty, "boxed map")?;
                self.expr(base)?;
                self.int_expr(rank)?;
                self.encoded(value, rsid)
            }
            ExprKind::MapBuild { bind, set, rank, value, .. } => {
                let Ty::Enc(rsid) = value.ty else { return no("boxed map entry") };
                self.map_dims(e.ty)?;
                self.result_buf(e.ty, "boxed map")?;
                self.loop_start(set)?;
                self.int_expr(rank)?;
                self.encoded(value, rsid)?;
                self.foreach(*bind, set, None)
            }
            ExprKind::MapMerge(a, b) => {
                self.map_dims(e.ty)?;
                self.result_buf(e.ty, "boxed map")?;
                self.expr(a)?;
                self.expr(b)
            }
            ExprKind::MapDel { base, rank, .. } => {
                self.map_dims(e.ty)?;
                self.result_buf(e.ty, "boxed map")?;
                self.expr(base)?;
                self.int_expr(rank)
            }
            ExprKind::SortedMapGet { base, key } | ExprKind::SortedMapMember { base, key } => {
                self.sorted_map_dims(base.ty)?;
                self.expr(base)?;
                self.expr(key)
            }
            ExprKind::SortedMapPut { base, key, value, .. } => {
                let Ty::Enc(rsid) = value.ty else { return no("boxed map entry") };
                self.sorted_map_dims(e.ty)?;
                self.result_buf(e.ty, "boxed map")?;
                self.expr(base)?;
                self.expr(key)?;
                self.encoded(value, rsid)
            }
            ExprKind::SortedMapDel { base, key, .. } => {
                self.sorted_map_dims(e.ty)?;
                self.result_buf(e.ty, "boxed map")?;
                self.expr(base)?;
                self.expr(key)
            }
            ExprKind::SortedMapBuild { bind, set, key, value, .. } => {
                let Ty::Enc(ksid) = key.ty else { return no("boxed map key") };
                let Ty::Enc(rsid) = value.ty else { return no("boxed map entry") };
                self.sorted_map_dims(e.ty)?;
                self.result_buf(e.ty, "boxed map")?;
                self.loop_start(set)?;
                self.encoded(key, ksid)?;
                self.encoded(value, rsid)?;
                self.foreach(*bind, set, None)
            }
            ExprKind::SortedMapMerge(a, b) => {
                self.sorted_map_dims(e.ty)?;
                self.result_buf(e.ty, "boxed map")?;
                self.expr(a)?;
                self.expr(b)
            }
            ExprKind::SortedMapDom(m) => {
                self.sorted_map_dims(m.ty)?;
                self.result_buf(e.ty, "boxed map domain")?;
                self.expr(m)
            }
            _ => unreachable!("not a map expression"),
        }
    }

    fn expr_set(&mut self, e: &Expr) -> R<()> {
        match &*e.kind {
            ExprKind::BitMember { set, rank } => {
                let Ty::Enc(_) = set.ty else { return no("boxed membership") };
                self.expr(set)?;
                self.int_expr(rank)
            }
            ExprKind::BitSetOp(_, a, b) => {
                self.result_buf(e.ty, "boxed set")?;
                self.expr(a)?;
                self.expr(b)
            }
            ExprKind::BitCard(s) => {
                let Ty::Enc(_) = s.ty else { return no("boxed cardinality") };
                self.expr(s)
            }
            ExprKind::Rank(x) | ExprKind::Recode { x, .. } | ExprKind::Lookup { x, .. } => self.expr(x),
            ExprKind::Concat(xs) | ExprKind::Pack { parts: xs, .. } => {
                self.result_buf(e.ty, "boxed construction")?;
                for x in xs {
                    let Ty::Enc(_) = x.ty else { return no("boxed part") };
                    self.expr(x)?;
                }
                Ok(())
            }
            ExprKind::BitSet(rs) => {
                self.result_buf(e.ty, "boxed set")?;
                self.universe(e.ty)?;
                for r in rs {
                    self.int_expr(r)?;
                }
                Ok(())
            }
            ExprKind::UnionField { base, locs } => {
                if locs.iter().all(|o| !matches!(o, Some(FieldLoc::Bits(_)))) {
                    for o in locs.iter() {
                        if let Some(FieldLoc::Words(x)) = o {
                            i32::try_from(*x).map_err(|_| Unsupported("union field offset exceeds i32".into()))?;
                        }
                    }
                    self.expr(base)
                } else {
                    for o in locs.iter() {
                        if union_loc_desc(*o).is_none() {
                            return no("union field descriptor overflow");
                        }
                    }
                    self.expr(base)?;
                    self.buf(1)
                }
            }
            ExprKind::UnionFieldInt { base, entries } => {
                for o in entries.iter() {
                    if union_loc_desc(o.map(|x| x.0)).is_none() {
                        return no("union field descriptor overflow");
                    }
                }
                self.expr(base)
            }
            ExprKind::SortedMember { set, elem, .. } => {
                self.expr(set)?;
                self.expr(elem)
            }
            ExprKind::RankUnion { x, .. } => {
                let Ty::Enc(xsid) = x.ty else { return no("boxed union") };
                let Shape::Union(_) = self.ty.shape(xsid) else { return no("RankUnion of non-union") };
                self.expr(x)
            }
            ExprKind::RankFlat { x, .. } => {
                let Ty::Enc(xsid) = x.ty else { return no("boxed product") };
                if FieldLayout::of_shape(self.ty.shape(xsid)).is_none() {
                    return no("RankFlat of non-product");
                }
                self.expr(x)
            }
            ExprKind::SortedInsert { set, elem, .. } => {
                self.result_buf(e.ty, "boxed set")?;
                self.expr(set)?;
                self.expr(elem)
            }
            ExprKind::SortedOp { a, b, .. } => {
                self.result_buf(e.ty, "boxed set")?;
                self.expr(a)?;
                self.expr(b)
            }
            _ => unreachable!("not a set expression"),
        }
    }

    fn ref_op(&mut self, e: &Expr, op: &RefOp, args: &[Expr]) -> R<()> {
        if self.in_fn {
            return no("value store operation in a compiled function");
        }
        match op {
            RefOp::ToInt | RefOp::ToBool => return self.expr(&args[0]),
            RefOp::FromInt => {
                self.result_buf(e.ty, "value store result")?;
                return self.int_expr(&args[0]);
            }
            RefOp::FromBool => {
                self.result_buf(e.ty, "value store result")?;
                return self.bool_expr(&args[0]);
            }
            _ => {}
        }
        let table = self.refops.ok_or_else(|| Unsupported("no value store operation table".into()))?;
        if table.id(op, args.len()).is_none() {
            return no("value store operation not in the table");
        }
        for a in args {
            match a.ty {
                Ty::Int => self.int_expr(a)?,
                Ty::Bool => self.bool_expr(a)?,
                Ty::Enc(_) => self.expr(a)?,
                Ty::Val => return no("boxed argument of a value store operation"),
            }
        }
        self.charge_stack_words(args.len().max(1))?;
        if *op == RefOp::Eq {
            return Ok(());
        }
        match e.ty {
            Ty::Int | Ty::Bool => Ok(()),
            Ty::Enc(_) => self.result_buf(e.ty, "value store result").map(|_| ()),
            Ty::Val => no("boxed value store result"),
        }
    }
}
