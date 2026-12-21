//! Expression capability and mixed-region planning for [`super::build::Planner`],
//! plus constant/union descriptor validators shared by `Planner`, `cgen`, and `jit`.

use tlx_layout::layout::{self, bitset_universe, MapDims};
use tlx_layout::Shape;

use super::build::{check_unrank, no, Planner, Unsupported, R};
use super::site;
use crate::enc::mixed::RegionCtx;
use crate::ir::encoding::union_loc_desc;
use crate::ir::visit::EncodedFamily;
use crate::ir::*;
use crate::types::{scalar_arm, Typing};

/// Validate and encode a typed constant into fixed words within `MAX_NATIVE_STACK_BYTES`.
pub(crate) fn encode_const_words(ty: &Typing, sid: ShapeId, v: &tlx_value::Value) -> Result<Vec<u64>, &'static str> {
    let nw = ty.words(sid) as usize;
    if nw.checked_mul(8).is_none_or(|b| b > crate::MAX_NATIVE_STACK_BYTES) {
        return Err("native constant exceeds stack budget");
    }
    let mut w = vec![0u64; nw];
    layout::encode(ty.shape(sid), v, &mut w).map_err(|_| "constant outside its shape")?;
    Ok(w)
}

/// Validated `UnionField` lookup table: word offsets (`i32`, `-1` for missing arms)
/// when no arm is bit-packed, or packed scalar descriptors (`i64`) otherwise.
pub(crate) enum UnionFieldDescs {
    Words(Vec<i32>),
    Packed(Vec<i64>),
}

/// Validate and build lookup descriptors for [`ExprKind::UnionField`].
pub(crate) fn union_field_descs(locs: &[Option<FieldLoc>]) -> Result<UnionFieldDescs, &'static str> {
    if locs.iter().all(|o| !matches!(o, Some(FieldLoc::Bits(_)))) {
        locs.iter()
            .map(|o| match o {
                Some(FieldLoc::Words(x)) => i32::try_from(*x).map_err(|_| "union field offset exceeds i32"),
                _ => Ok(-1),
            })
            .collect::<Result<Vec<_>, _>>()
            .map(UnionFieldDescs::Words)
    } else {
        locs.iter()
            .map(|o| union_loc_desc(*o).ok_or("union field descriptor overflow"))
            .collect::<Result<Vec<_>, _>>()
            .map(UnionFieldDescs::Packed)
    }
}

/// Validate and build `(descriptors, lo_offsets)` for [`ExprKind::UnionFieldInt`].
pub(crate) fn union_field_int_descs(entries: &[Option<(FieldLoc, i64)>]) -> Result<(Vec<i64>, Vec<i64>), &'static str> {
    let descs =
        entries.iter().map(|o| union_loc_desc(o.map(|x| x.0)).ok_or("union field descriptor overflow")).collect::<Result<Vec<_>, _>>()?;
    let los = entries.iter().map(|o| o.map_or(0, |x| x.1)).collect();
    Ok((descs, los))
}

impl Planner<'_> {
    pub(super) fn bool_expr(&mut self, e: &Expr) -> R<()> {
        if e.ty == Ty::Bool {
            self.expr(e)
        } else {
            no("non-boolean condition")
        }
    }

    pub(super) fn int_expr(&mut self, e: &Expr) -> R<()> {
        if e.ty == Ty::Int {
            self.expr(e)
        } else {
            no("non-integer operand")
        }
    }

    fn opt_buf(&mut self, need: bool) -> R<()> {
        if need {
            self.buf(1)
        } else {
            Ok(())
        }
    }

    fn plan_loop(&mut self, bind: Temp, set: &Expr, body: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        self.loop_start(set)?;
        body(self)?;
        self.foreach(bind, set, None)
    }

    fn map_result(&mut self, ty: Ty, sorted: bool) -> R<()> {
        if sorted {
            self.sorted_map_dims(ty)?;
        } else {
            self.map_dims(ty)?;
        }
        self.result_buf(ty, "boxed map").map(|_| ())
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
                (Ty::Enc(sid), v) => encode_const_words(self.ty, sid, v).map(|_| ()).map_err(|m| Unsupported(m.into())),
                _ => no("boxed constant"),
            },
            ExprKind::ConstWords(_) => Ok(()),
            ExprKind::ConstElems { .. }
            | ExprKind::IntRange(..)
            | ExprKind::Subsets { .. }
            | ExprKind::OrderedSet { .. }
            | ExprKind::SortedMapKeys { .. }
            | ExprKind::RefElems(_) => no("iteration source outside iteration"),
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
            ExprKind::Fail(_) if e.ty != Ty::Val || self.mixing => Ok(()),
            ExprKind::Fail(_) => no("boxed failure"),
            ExprKind::Var(i) | ExprKind::NextVar(i) => {
                let Ty::Enc(_) = e.ty else { return no("boxed variable read") };
                self.opt_buf(matches!(self.ty.var_loc(*i as usize), FieldLoc::Bits(_)))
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
            ExprKind::Eq(a, b)
                if matches!((a.ty, b.ty), (Ty::Int, Ty::Int) | (Ty::Bool, Ty::Bool))
                    || matches!((a.ty, b.ty), (Ty::Enc(x), Ty::Enc(y)) if x == y) =>
            {
                self.expr(a)?;
                self.expr(b)
            }
            ExprKind::Eq(..) => no("boxed equality"),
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
            ExprKind::Exists { bind, set, body } | ExprKind::Forall { bind, set, body } | ExprKind::Choose { bind, set, body } => {
                if matches!(&*e.kind, ExprKind::Choose { .. }) && !matches!(e.ty, Ty::Int | Ty::Bool) {
                    self.result_buf(e.ty, "boxed CHOOSE")?;
                }
                self.plan_loop(*bind, set, |p| p.bool_expr(body))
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
            other => match other.encoded_family() {
                Some(EncodedFamily::Map) => self.expr_map(e),
                Some(EncodedFamily::Seq | EncodedFamily::Set) => self.expr_seq_set(e),
                None => unreachable!("non-encoded ExprKind not handled: {}", other.kind_name()),
            },
        }
    }

    fn expr_convert(&mut self, x: &Expr, to: Ty) -> R<()> {
        match (x.ty, to) {
            (Ty::Enc(sid), Ty::Int | Ty::Bool) => match (self.ty.shape(sid), to) {
                (Shape::Int { .. }, Ty::Int) | (Shape::Bool, Ty::Bool) if self.is_packed_var(x) => Ok(()),
                (Shape::Int { .. }, Ty::Int) | (Shape::Bool, Ty::Bool) | (Shape::Dyn, _) => self.expr(x),
                _ => no("conversion to scalar"),
            },
            (_, Ty::Enc(sid)) => self.encoded(x, sid),
            (f, t) => no(format!("conversion {f:?} -> {t:?}")),
        }
    }

    fn expr_seq_set(&mut self, e: &Expr) -> R<()> {
        match &*e.kind {
            ExprKind::SeqLen(x) | ExprKind::Rank(x) | ExprKind::Recode { x, .. } | ExprKind::Lookup { x, .. } => self.expr(x),
            ExprKind::SortedMember { set: a, elem: b, .. } => {
                self.expr(a)?;
                self.expr(b)
            }
            ExprKind::BitSetOp(_, a, b)
            | ExprKind::SortedOp { a, b, .. }
            | ExprKind::SortedInsert { set: a, elem: b, .. }
            | ExprKind::SeqConcat { a, b, .. }
            | ExprKind::SeqAppend { base: a, value: b, .. } => {
                self.result_buf(e.ty, "boxed encoded op")?;
                self.expr(a)?;
                self.expr(b)
            }
            ExprKind::Slice { base, loc } => {
                self.expr(base)?;
                self.opt_buf(matches!(loc, FieldLoc::Bits(_)))
            }
            ExprKind::Index { base, arg, map, slot } => {
                self.expr(base)?;
                self.slot_or(arg, map)?;
                self.opt_buf(matches!(slot, SlotLayout::Bits { .. }))
            }
            ExprKind::SeqIndex { base, arg, slot } => {
                self.expr(base)?;
                self.int_expr(arg)?;
                self.opt_buf(matches!(slot, SlotLayout::Bits { .. }))
            }
            ExprKind::ExceptAt { base, value, .. } => {
                let Ty::Enc(_) = value.ty else { return no("boxed EXCEPT value") };
                self.result_buf(e.ty, "boxed EXCEPT")?;
                self.expr(base)?;
                self.expr(value)
            }
            ExprKind::SeqTail { base, .. }
            | ExprKind::SeqSub { base, .. }
            | ExprKind::SeqFilter { seq: base, .. }
            | ExprKind::ExceptIndex { base, .. } => {
                self.result_buf(e.ty, "boxed encoded op")?;
                self.expr(base)?;
                match &*e.kind {
                    ExprKind::SeqTail { .. } => Ok(()),
                    ExprKind::SeqSub { lo, hi, .. } => {
                        self.int_expr(lo)?;
                        self.int_expr(hi)
                    }
                    ExprKind::SeqFilter { pred, slot, .. } => {
                        self.bool_expr(pred)?;
                        if matches!(slot, SlotLayout::Bits { .. }) {
                            self.charge_stack_words(1)
                        } else {
                            Ok(())
                        }
                    }
                    ExprKind::ExceptIndex { arg, map, value, .. } => {
                        self.slot_or(arg, map)?;
                        self.expr(value)
                    }
                    _ => unreachable!(),
                }
            }
            ExprKind::Filter { .. }
            | ExprKind::MapSet { .. }
            | ExprKind::Fold { .. }
            | ExprKind::IterFold { .. }
            | ExprKind::UnionFold { .. }
            | ExprKind::Collect { .. } => self.expr_loop_builder(e),
            ExprKind::BitCard(s) | ExprKind::BitMember { set: s, .. } => {
                let Ty::Enc(_) = s.ty else { return no("boxed bitset op") };
                self.expr(s)?;
                if let ExprKind::BitMember { rank, .. } = &*e.kind {
                    self.int_expr(rank)
                } else {
                    Ok(())
                }
            }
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
                rs.iter().try_for_each(|r| self.int_expr(r))
            }
            ExprKind::UnionField { base, locs } => {
                let descs = union_field_descs(locs).map_err(|m| Unsupported(m.into()))?;
                self.expr(base)?;
                self.opt_buf(matches!(descs, UnionFieldDescs::Packed(_)))
            }
            ExprKind::UnionFieldInt { base, entries } => {
                union_field_int_descs(entries).map_err(|m| Unsupported(m.into()))?;
                self.expr(base)
            }
            ExprKind::RankUnion { x, .. } | ExprKind::RankFlat { x, .. } => {
                let Ty::Enc(xsid) = x.ty else { return no("boxed rank operand") };
                let ok = match &*e.kind {
                    ExprKind::RankUnion { .. } => matches!(self.ty.shape(xsid), Shape::Union(_)),
                    _ => FieldLayout::of_shape(self.ty.shape(xsid)).is_some(),
                };
                if !ok {
                    return no("invalid rank shape");
                }
                self.expr(x)
            }
            _ => unreachable!("not a sequence/set expression"),
        }
    }

    fn expr_loop_builder(&mut self, e: &Expr) -> R<()> {
        match &*e.kind {
            ExprKind::Filter { set, pred, .. } => {
                let Ty::Enc(sid) = e.ty else { return no("boxed filter") };
                let Shape::Set { elem, .. } = self.ty.shape(sid).clone() else { return no("filter over a non-set") };
                self.buf(self.words(sid))?;
                self.bool_expr(pred)?;
                self.expr(set)?;
                if bitset_universe(&elem).is_some() {
                    let kk = check_unrank(self.ty, &elem, &mut self.stack).map_err(Unsupported)?;
                    self.charge_stack_words(kk)
                } else {
                    self.find_sid(&elem).map(|_| ())
                }
            }
            ExprKind::MapSet { bind, set, elem, cond } => {
                let Ty::Enc(sid) = e.ty else { return no("boxed set") };
                let Shape::Set { elem: es, .. } = self.ty.shape(sid).clone() else { return no("map into a non-set") };
                self.buf(self.words(sid))?;
                self.plan_loop(*bind, set, |p| {
                    if bitset_universe(&es).is_some() {
                        p.int_expr(elem)?;
                    } else {
                        p.expr(elem)?;
                        p.find_sid(&es)?;
                    }
                    if let Some(c) = cond {
                        p.bool_expr(c)?;
                    }
                    Ok(())
                })
            }
            ExprKind::Fold { bind, set, body, .. } => self.plan_loop(*bind, set, |p| p.int_expr(body)),
            ExprKind::IterFold { init, bind, set, body, .. } => {
                match e.ty {
                    Ty::Bool | Ty::Int => {}
                    Ty::Enc(sid) => self.buf(self.words(sid))?,
                    Ty::Val => return no("boxed IterFold"),
                }
                self.expr(init)?;
                self.plan_loop(*bind, set, |p| p.expr(body))
            }
            ExprKind::UnionFold { bind, set, body } | ExprKind::Collect { bind, set, elem: body } => {
                let Ty::Enc(sid) = e.ty else { return no("boxed loop result") };
                if matches!(&*e.kind, ExprKind::Collect { .. }) && !matches!(self.ty.shape(sid), Shape::Seq { .. }) {
                    return no("collect into a non-sequence");
                }
                self.buf(self.words(sid))?;
                self.plan_loop(*bind, set, |p| p.expr(body))
            }
            _ => unreachable!("not a loop builder expression"),
        }
    }

    fn expr_map(&mut self, e: &Expr) -> R<()> {
        match &*e.kind {
            ExprKind::MapGet { base, rank } => {
                let MapDims { slot, .. } = self.map_dims(base.ty)?;
                self.expr(base)?;
                self.int_expr(rank)?;
                self.opt_buf(matches!(slot, SlotLayout::Bits { .. }))
            }
            ExprKind::MapDel { base, rank, .. } => {
                self.map_result(e.ty, false)?;
                self.expr(base)?;
                self.int_expr(rank)
            }
            ExprKind::SortedMapGet { base, key } | ExprKind::SortedMapMember { base, key } => {
                self.sorted_map_dims(base.ty)?;
                self.expr(base)?;
                self.expr(key)
            }
            ExprKind::MapMerge(a, b) | ExprKind::SortedMapMerge(a, b) | ExprKind::SortedMapDel { base: a, key: b, .. } => {
                self.map_result(e.ty, !matches!(&*e.kind, ExprKind::MapMerge(..)))?;
                self.expr(a)?;
                self.expr(b)
            }
            ExprKind::MapPut { base, rank: k, value, .. } | ExprKind::SortedMapPut { base, key: k, value, .. } => {
                let sorted = matches!(&*e.kind, ExprKind::SortedMapPut { .. });
                let Ty::Enc(rsid) = value.ty else { return no("boxed map entry") };
                self.map_result(e.ty, sorted)?;
                self.expr(base)?;
                if sorted {
                    self.expr(k)?
                } else {
                    self.int_expr(k)?
                };
                self.encoded(value, rsid)
            }
            ExprKind::MapBuild { bind, set, rank: k, value, .. } | ExprKind::SortedMapBuild { bind, set, key: k, value, .. } => {
                let sorted = matches!(&*e.kind, ExprKind::SortedMapBuild { .. });
                let ksid = if sorted {
                    let Ty::Enc(ks) = k.ty else { return no("boxed map key") };
                    Some(ks)
                } else {
                    None
                };
                let Ty::Enc(rsid) = value.ty else { return no("boxed map entry") };
                self.map_result(e.ty, sorted)?;
                self.plan_loop(*bind, set, |p| {
                    if let Some(ks) = ksid {
                        p.encoded(k, ks)?
                    } else {
                        p.int_expr(k)?
                    };
                    p.encoded(value, rsid)
                })
            }
            ExprKind::SortedMapDom(m) => {
                self.sorted_map_dims(m.ty)?;
                self.result_buf(e.ty, "boxed map domain")?;
                self.expr(m)
            }
            _ => unreachable!("not a map expression"),
        }
    }

    fn ref_op(&mut self, e: &Expr, op: &RefOp, args: &[Expr]) -> R<()> {
        if self.in_fn {
            return no("value store operation in a compiled function");
        }
        match op {
            RefOp::ToInt | RefOp::ToBool => return self.expr(&args[0]),
            RefOp::FromInt | RefOp::FromBool => {
                self.result_buf(e.ty, "value store result")?;
                return if *op == RefOp::FromInt { self.int_expr(&args[0]) } else { self.bool_expr(&args[0]) };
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
