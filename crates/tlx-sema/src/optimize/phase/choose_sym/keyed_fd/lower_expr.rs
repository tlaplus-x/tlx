//! Expression, predicate, and choice lowering for `KeyedFdChooseCertificate`.
//!
//! Splits expression/test lowering and pure AST utilities out of `lower.rs`
//! so branch/update lowering and expression/choice lowering stay cohesive.

use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, visit};
use tlx_front::cfg::CfgValue;

use super::super::super::{domain::Atom, sym_groups::GroupMask, variable};
use super::super::domain_infer::{exact_k_subset_family, expr_has_choose};
use super::ir::*;
use super::lower::{FdLowerer, LowerEnv, MAX_FINITE_QUANT_EXPANSIONS};
use super::schema::{
    expr_group_mask, extract_const_atom, extract_const_atom_set, match_chained_var_app, ConstAtom, FdVarKind, KeyedMapSchema,
    MapEntrySchema, MsgSetSchema, MsgVariantSchema,
};

impl<'a> FdLowerer<'a> {
    pub(super) fn lower_key_ref(&self, e: &Expr, env: &LowerEnv) -> Option<(FdKeyRef, GroupMask)> {
        match &*e.kind {
            ExprKind::Local(l) => {
                let (idx, mask) = env.key_index(*l)?;
                Some((FdKeyRef::Bound(idx), mask))
            }
            ExprKind::Field { record, field } => {
                let ExprKind::Local(ml) = &*record.kind else { return None };
                let (mi, ms_id, tag_hint) = env.msg_index(*ml)?;
                let ms = &self.schema.msg_sets[ms_id];
                let resolve_on_variant = |v: &MsgVariantSchema| -> Option<(FdKeyRef, GroupMask)> {
                    if let Some(ci) = v.fd_sym_index(field) {
                        Some((FdKeyRef::MsgFdKey(mi, ci), v.fd_sym_fields[ci].1))
                    } else {
                        v.extra_sym_index(field).map(|ci| (FdKeyRef::MsgExtraKey(mi, ci), v.extra_sym_fields[ci].1))
                    }
                };
                match tag_hint {
                    Some(tid) => resolve_on_variant(&ms.variants[tid]),
                    None => {
                        let first = resolve_on_variant(ms.variants.first()?)?;
                        ms.variants.iter().skip(1).all(|v| resolve_on_variant(v).as_ref() == Some(&first)).then_some(first)
                    }
                }
            }
            _ => None,
        }
    }

    pub(super) fn lower_data_ref(&mut self, e: &Expr, env: &LowerEnv) -> Option<FdDataRef> {
        if let Some(idx) = env.find_hoisted_extremum(e) {
            return Some(FdDataRef::LocalData(idx));
        }
        if let Some(ca) = extract_const_atom(e) {
            return Some(FdDataRef::ConstData(self.consts.intern_data(ca)));
        }
        if let ExprKind::Local(l) = &*e.kind {
            if let Some(di) = env.data_index(*l) {
                return Some(FdDataRef::LocalData(di));
            }
        }
        if let ExprKind::Field { record, field } = &*e.kind {
            if let ExprKind::Local(ml) = &*record.kind {
                if let Some((mi, ms_id, tag_hint)) = env.msg_index(*ml) {
                    let ms = &self.schema.msg_sets[ms_id];
                    if let Some(v) = tag_hint.map(|t| &ms.variants[t]) {
                        if let Some(ci) = v.fd_data_index(field) {
                            return Some(FdDataRef::MsgFdData(mi, ci));
                        }
                    } else if let Some(first_ci) = ms.variants.first().and_then(|v| v.fd_data_index(field)) {
                        if ms.variants.iter().skip(1).all(|v| v.fd_data_index(field) == Some(first_ci)) {
                            return Some(FdDataRef::MsgFdData(mi, first_ci));
                        }
                    }
                }
            }
            if let Some((mv, idxs)) = match_chained_var_app(record) {
                if let Some(map) = self.schema.map_for_var(mv) {
                    if let MapEntrySchema::Record { tracked_data_fields, .. } = &map.entry {
                        if let Some(ci) = tracked_data_fields.iter().position(|f| f == field) {
                            let krs = self.lower_map_index_refs(map, &idxs, env)?;
                            return Some(FdDataRef::MapTrackedData(map.map_id, krs, ci));
                        }
                    }
                }
            }
        }
        // Fallback: key-free leaf data expression.
        let spec = self.lower_leaf_spec(e, env)?;
        Some(FdDataRef::Leaf(spec))
    }

    pub(super) fn lower_map_index_refs(&self, map: &KeyedMapSchema, idxs: &[&Expr], env: &LowerEnv) -> Option<Vec<FdKeyRef>> {
        if idxs.len() != map.key_masks.len() {
            return None;
        }
        let mut krs = Vec::with_capacity(idxs.len());
        for (idx_e, &expected_mask) in idxs.iter().zip(&map.key_masks) {
            let (kr, m) = self.lower_key_ref(idx_e, env)?;
            if m != expected_mask {
                return None;
            }
            krs.push(kr);
        }
        Some(krs)
    }

    pub(super) fn lower_leaf_spec(&mut self, e: &Expr, env: &LowerEnv) -> Option<FdLeafSpec> {
        let mut map_reads = Vec::new();
        self.validate_leaf_expr(e, env, &mut map_reads)?;
        let id = self.intern_expr_atom(e);
        Some(FdLeafSpec { id, map_reads })
    }

    pub(super) fn validate_leaf_expr(&self, e: &Expr, env: &LowerEnv, map_reads: &mut Vec<(usize, Vec<FdKeyRef>)>) -> Option<()> {
        if env.find_hoisted_extremum(e).is_some() {
            return Some(());
        }
        match &*e.kind {
            ExprKind::Num(_) | ExprKind::Bool(_) => Some(()),
            ExprKind::Str(s) => (!self.all_keys.contains(&Atom::Str(s.clone()))).then_some(()),
            ExprKind::CfgLiteral(cv) => (!cfg_val_mentions_keys(cv, self.all_keys)).then_some(()),
            ExprKind::Const(cid) => {
                let cname = &self.program.consts[cid.idx()].name;
                if let Some(cval) = self.cfg.last_constant_value(cname) {
                    if cfg_val_mentions_keys(cval, self.all_keys) {
                        return None;
                    }
                }
                Some(())
            }
            ExprKind::Var(v) => matches!(self.schema.vars[v.idx()], FdVarKind::Core).then_some(()),
            ExprKind::Local(l) => {
                if env.free_locals.contains(l) || env.data_index(*l).is_some() || env.vals.contains(l) {
                    Some(())
                } else {
                    None
                }
            }
            ExprKind::Field { record, field } => {
                if let ExprKind::Local(ml) = &*record.kind {
                    if let Some((_, ms_id, tag_hint)) = env.msg_index(*ml) {
                        let ms = &self.schema.msg_sets[ms_id];
                        if let Some(tid) = tag_hint {
                            let v = &ms.variants[tid];
                            if !v.all_fields.contains(field) || v.sym_field_mask(field).is_some() {
                                return None;
                            }
                            return Some(());
                        }
                        if ms.variants.iter().all(|v| v.all_fields.contains(field) && v.sym_field_mask(field).is_none()) {
                            return Some(());
                        }
                        return None;
                    }
                }
                self.validate_leaf_expr(record, env, map_reads)
            }
            ExprKind::FnApp { .. } => {
                if let Some((mv, idxs)) = match_chained_var_app(e) {
                    if let Some(map) = self.schema.map_for_var(mv) {
                        let krs = self.lower_map_index_refs(map, &idxs, env)?;
                        map_reads.push((map.map_id, krs));
                        return Some(());
                    }
                }
                let ExprKind::FnApp { func, args } = &*e.kind else { unreachable!() };
                self.validate_leaf_expr(func, env, map_reads)?;
                for a in args {
                    self.validate_leaf_expr(a, env, map_reads)?;
                }
                Some(())
            }
            ExprKind::Choose { .. } => None,
            ExprKind::Builtin { op: B::MapThenFoldSet, .. } => None,
            ExprKind::Quant { bounds, body, .. } | ExprKind::FnConstruct { bounds, body } | ExprKind::SetMap { expr: body, bounds } => {
                let mut inner = env.clone();
                for b in bounds {
                    self.validate_leaf_expr(&b.set, &inner, map_reads)?;
                    for &l in b.vars.locals() {
                        inner = inner.push_free(l);
                    }
                }
                self.validate_leaf_expr(body, &inner, map_reads)
            }
            ExprKind::SetFilter { bound, pred } => {
                self.validate_leaf_expr(&bound.set, env, map_reads)?;
                let mut inner = env.clone();
                for &l in bound.vars.locals() {
                    inner = inner.push_free(l);
                }
                self.validate_leaf_expr(pred, &inner, map_reads)
            }
            _ => {
                let mut ok = true;
                visit::children(e, &mut |c| {
                    if ok && self.validate_leaf_expr(c, env, map_reads).is_none() {
                        ok = false;
                    }
                });
                ok.then_some(())
            }
        }
    }

    /// Lower a sequence of conjuncts left-to-right, refining `tag_hint` on bound message
    /// locals once an unambiguous direct `m.tag = const` conjunct has been lowered.
    pub(super) fn lower_and_with_env(&mut self, es: &[Expr], env: &LowerEnv) -> Option<(FdPureTest, LowerEnv)> {
        let mut flat = Vec::new();
        for e in es {
            collect_and_items(e, &mut flat);
        }
        let mut cur_env = env.clone();
        let mut items = Vec::with_capacity(flat.len());
        for c in flat {
            items.push(self.lower_pure_test(c, &cur_env)?);
            for (loc, ms_id, tag_hint) in &mut cur_env.msgs {
                if tag_hint.is_some() {
                    continue;
                }
                let ms = &self.schema.msg_sets[*ms_id];
                if let Some(tf) = &ms.tag_field {
                    if let Some(tv) = find_direct_field_const_eq(c, *loc, tf) {
                        if let Some(v) = ms.variant_by_tag(Some(&tv)) {
                            *tag_hint = Some(v.tag_id);
                        }
                    }
                }
            }
        }
        Some((FdPureTest::conj_all(items), cur_env))
    }

    /// Lower a pure (choice-free) boolean expression to `FdPureTest`.
    pub(super) fn lower_pure_test(&mut self, e: &Expr, env: &LowerEnv) -> Option<FdPureTest> {
        match &*e.kind {
            ExprKind::Bool(b) => Some(FdPureTest::Truth(*b)),
            ExprKind::And(es) => Some(self.lower_and_with_env(es, env)?.0),
            ExprKind::Or(es) => {
                let mut items = Vec::with_capacity(es.len());
                for c in es {
                    items.push(self.lower_pure_test(c, env)?);
                }
                Some(FdPureTest::disj_all(items))
            }
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
                if let Some(abs) = self.try_lower_msg_key_absent(&args[0], env) {
                    return Some(abs);
                }
                Some(FdPureTest::Neg(Box::new(self.lower_pure_test(&args[0], env)?)))
            }
            ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 => {
                let (a, env_after_ante) = self.lower_and_with_env(std::slice::from_ref(&args[0]), env)?;
                let b = self.lower_pure_test(&args[1], &env_after_ante)?;
                Some(FdPureTest::Disj(Box::new(FdPureTest::Neg(Box::new(a))), Box::new(b)))
            }
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => self.lower_eq_test(&args[0], &args[1], false, env),
            ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => self.lower_eq_test(&args[0], &args[1], true, env),
            ExprKind::Builtin { op: B::In, args } if args.len() == 2 => self.lower_in_test(&args[0], &args[1], env),
            ExprKind::Builtin { op: B::SubsetEq, args } if args.len() == 2 => {
                if let Some(v) = variable(&args[0], false) {
                    if let Some(ms) = self.schema.msg_set_for_var(v) {
                        return self.lower_msg_set_subset_type(ms, &args[1], env);
                    }
                }
                Some(FdPureTest::Leaf(self.lower_leaf_spec(e, env)?))
            }
            ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 => {
                Some(FdPureTest::Neg(Box::new(self.lower_in_test(&args[0], &args[1], env)?)))
            }
            ExprKind::Quant { kind, bounds, body } => self.lower_quant_test(*kind, bounds, body, env),
            ExprKind::If { cond, then, els } => {
                let c = self.lower_pure_test(cond, env)?;
                let y = self.lower_pure_test(then, env)?;
                let n = self.lower_pure_test(els, env)?;
                Some(FdPureTest::Disj(
                    Box::new(FdPureTest::Conj(Box::new(c.clone()), Box::new(y))),
                    Box::new(FdPureTest::Conj(Box::new(FdPureTest::Neg(Box::new(c))), Box::new(n))),
                ))
            }
            _ => Some(FdPureTest::Leaf(self.lower_leaf_spec(e, env)?)),
        }
    }

    fn lower_eq_test(&mut self, lhs: &Expr, rhs: &Expr, negated: bool, env: &LowerEnv) -> Option<FdPureTest> {
        // 1. Key equality: `k1 = k2` / `k1 # k2`.
        if let (Some((kr1, _)), Some((kr2, _))) = (self.lower_key_ref(lhs, env), self.lower_key_ref(rhs, env)) {
            let t = FdPureTest::KeyEq(kr1, kr2);
            return Some(if negated { FdPureTest::Neg(Box::new(t)) } else { t });
        }
        // 2. Message tag equality: `m.tag_field = const` (both orders).
        for (a, b) in [(lhs, rhs), (rhs, lhs)] {
            if let ExprKind::Field { record, field } = &*a.kind {
                if let ExprKind::Local(ml) = &*record.kind {
                    if let Some((mi, ms_id, _)) = env.msg_index(*ml) {
                        let ms = &self.schema.msg_sets[ms_id];
                        if ms.tag_field.as_ref() == Some(field) {
                            let tv = extract_const_atom(b)?;
                            let variant = ms.variant_by_tag(Some(&tv))?;
                            let t = FdPureTest::MsgTagEq(mi, variant.tag_id);
                            return Some(if negated { FdPureTest::Neg(Box::new(t)) } else { t });
                        }
                    }
                }
            }
        }
        // 3. Scalar map equality to constant: `rmState[rm] = "working"`.
        if !negated {
            for (a, b) in [(lhs, rhs), (rhs, lhs)] {
                if let Some((mv, idxs)) = match_chained_var_app(a) {
                    if let Some(map) = self.schema.map_for_var(mv) {
                        if matches!(map.entry, MapEntrySchema::Scalar) {
                            if let Some(ca) = extract_const_atom(b) {
                                let krs = self.lower_map_index_refs(map, &idxs, env)?;
                                let cid = self.consts.intern_val(ca);
                                return Some(FdPureTest::MapEqConst(map.map_id, krs, cid));
                            }
                        }
                    }
                }
            }
        }
        // 4. Data equality/inequality to constant: `maxbal = -1`, `bal # 0`.
        for (a, b) in [(lhs, rhs), (rhs, lhs)] {
            if let Some(ca) = extract_const_atom(b) {
                if let Some(dr) = self.lower_data_ref(a, env) {
                    let cid = self.consts.intern_data(ca);
                    return Some(if negated { FdPureTest::DataNeqConst(dr, cid) } else { FdPureTest::DataEqConst(dr, cid) });
                }
            }
        }
        // 5. General key-free leaf equality/inequality.
        let eq_expr =
            Expr::new(ExprKind::Builtin { op: if negated { B::Neq } else { B::Eq }, args: vec![lhs.clone(), rhs.clone()] }, lhs.span);
        Some(FdPureTest::Leaf(self.lower_leaf_spec(&eq_expr, env)?))
    }

    fn lower_in_test(&mut self, elem: &Expr, set_expr: &Expr, env: &LowerEnv) -> Option<FdPureTest> {
        // 1. `k \in Group`
        if let Some((kr, _)) = self.lower_key_ref(elem, env) {
            if let Some(mask) = expr_group_mask(self.domains, self.groups, self.all_keys, set_expr) {
                return Some(FdPureTest::InGroup(kr, mask));
            }
            if let ExprKind::Local(sl) = &*set_expr.kind {
                if let Some((sub_idx, _)) = env.subset_index(*sl) {
                    return Some(FdPureTest::InSubset(kr, sub_idx));
                }
            }
        }
        // 2. `[type |-> ..., ...] \in msgs`
        if let Some(mv) = variable(set_expr, false) {
            if let Some(ms) = self.schema.msg_set_for_var(mv) {
                if let ExprKind::Record(fields) = &*elem.kind {
                    return self.lower_record_in_msg_set(ms, fields, env);
                }
            }
        }
        // 3. `map \in [G1 -> ... -> S]` (e.g. `PCTypeOK` for `rmState` and `aState`)
        if let Some(v) = variable(elem, false) {
            if let Some(map) = self.schema.map_for_var(v) {
                return self.lower_map_in_func_set(map, set_expr, env);
            }
            if let Some(ms) = self.schema.msg_set_for_var(v) {
                if let ExprKind::Builtin { op: B::Subset, args } = &*set_expr.kind {
                    if let [msg_union] = args.as_slice() {
                        return self.lower_msg_set_subset_type(ms, msg_union, env);
                    }
                }
            }
        }
        // 4. Key-free leaf membership (`x \in Ballot`, etc.).
        let in_expr = Expr::new(ExprKind::Builtin { op: B::In, args: vec![elem.clone(), set_expr.clone()] }, elem.span);
        Some(FdPureTest::Leaf(self.lower_leaf_spec(&in_expr, env)?))
    }

    fn lower_record_in_msg_set(&mut self, ms: &MsgSetSchema, fields: &[(Arc<str>, Expr)], env: &LowerEnv) -> Option<FdPureTest> {
        let variant = ms.variant_for_record(fields)?;
        let fresh = LocalId(u32::MAX - (env.msgs.len() as u32) - 1);
        let env_m = env.push_msg(fresh, ms.msg_id, Some(variant.tag_id));
        let mut checks = vec![FdPureTest::MsgTagEq(0, variant.tag_id)];
        for (fname, fexpr) in fields {
            if ms.tag_field.as_ref() == Some(fname) {
                continue;
            }
            if let Some(ci) = variant.fd_sym_index(fname) {
                let (kr, m) = self.lower_key_ref(fexpr, &env_m)?;
                if m != variant.fd_sym_fields[ci].1 {
                    return None;
                }
                checks.push(FdPureTest::KeyEq(FdKeyRef::MsgFdKey(0, ci), kr));
            } else if let Some(ci) = variant.extra_sym_index(fname) {
                let (kr, m) = self.lower_key_ref(fexpr, &env_m)?;
                if m != variant.extra_sym_fields[ci].1 {
                    return None;
                }
                checks.push(FdPureTest::KeyEq(FdKeyRef::MsgExtraKey(0, ci), kr));
            } else {
                let mf =
                    Expr::new(ExprKind::Field { record: Expr::new(ExprKind::Local(fresh), fexpr.span), field: fname.clone() }, fexpr.span);
                let eq = Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![mf, fexpr.clone()] }, fexpr.span);
                checks.push(FdPureTest::Leaf(self.lower_leaf_spec(&eq, &env_m)?));
            }
        }
        Some(FdPureTest::MsgSome(ms.msg_id, Box::new(FdPureTest::conj_all(checks))))
    }

    fn lower_map_in_func_set(&mut self, map: &KeyedMapSchema, mut set_expr: &Expr, env: &LowerEnv) -> Option<FdPureTest> {
        let mut inner_env = env.clone();
        let mut bound_locs = Vec::new();
        for (dim, &expected_mask) in map.key_masks.iter().enumerate() {
            let ExprKind::FnSet { domain, range } = &*set_expr.kind else {
                return None;
            };
            let m = expr_group_mask(self.domains, self.groups, self.all_keys, domain)?;
            if m != expected_mask {
                return None;
            }
            let loc = LocalId(u32::MAX - 100 - (env.keys.len() + dim) as u32);
            inner_env = inner_env.push_key(loc, expected_mask);
            bound_locs.push(loc);
            set_expr = range;
        }
        // Build `map[loc_0]...[loc_{d-1}] \in set_expr` as a key-free leaf!
        let mut app = Expr::new(ExprKind::Var(map.var), set_expr.span);
        for loc in bound_locs {
            app = Expr::new(ExprKind::FnApp { func: app, args: vec![Expr::new(ExprKind::Local(loc), set_expr.span)] }, set_expr.span);
        }
        let check = Expr::new(ExprKind::Builtin { op: B::In, args: vec![app, set_expr.clone()] }, set_expr.span);
        let mut body = FdPureTest::Leaf(self.lower_leaf_spec(&check, &inner_env)?);
        for &mask in map.key_masks.iter().rev() {
            body = FdPureTest::All(mask, Box::new(body));
        }
        Some(body)
    }

    fn lower_msg_set_subset_type(&mut self, ms: &MsgSetSchema, msg_union: &Expr, env: &LowerEnv) -> Option<FdPureTest> {
        let mut rec_sets = Vec::new();
        collect_cup_items(msg_union, &mut rec_sets);
        let fresh = LocalId(u32::MAX - 200 - env.msgs.len() as u32);
        let mut variant_checks = Vec::new();
        for rs in rec_sets {
            let ExprKind::RecordSet(fields) = &*rs.kind else {
                return None;
            };
            let tag_vals: Vec<Option<ConstAtom>> = if let Some(tf) = &ms.tag_field {
                let (_, tset) = fields.iter().find(|(k, _)| k == tf)?;
                extract_const_atom_set(self.domains, tset)?.into_iter().map(Some).collect()
            } else {
                vec![None]
            };
            for tv in tag_vals {
                let Some(variant) = ms.variant_by_tag(tv.as_ref()) else {
                    continue;
                };
                if !variant.has_exact_fields(fields) {
                    return None;
                }
                let mut checks = vec![FdPureTest::MsgTagEq(0, variant.tag_id)];
                let env_v = env.push_msg(fresh, ms.msg_id, Some(variant.tag_id));
                for (fname, fset) in fields {
                    if ms.tag_field.as_ref() == Some(fname) {
                        continue;
                    }
                    if let Some(ci) = variant.fd_sym_index(fname) {
                        let m = expr_group_mask(self.domains, self.groups, self.all_keys, fset)?;
                        checks.push(FdPureTest::InGroup(FdKeyRef::MsgFdKey(0, ci), m));
                    } else if let Some(ci) = variant.extra_sym_index(fname) {
                        let m = expr_group_mask(self.domains, self.groups, self.all_keys, fset)?;
                        checks.push(FdPureTest::InGroup(FdKeyRef::MsgExtraKey(0, ci), m));
                    } else {
                        let mf = Expr::new(
                            ExprKind::Field { record: Expr::new(ExprKind::Local(fresh), fset.span), field: fname.clone() },
                            fset.span,
                        );
                        let mem = Expr::new(ExprKind::Builtin { op: B::In, args: vec![mf, fset.clone()] }, fset.span);
                        checks.push(FdPureTest::Leaf(self.lower_leaf_spec(&mem, &env_v)?));
                    }
                }
                variant_checks.push(FdPureTest::conj_all(checks));
            }
        }
        if variant_checks.is_empty() {
            return None;
        }
        Some(FdPureTest::MsgAll(ms.msg_id, Box::new(FdPureTest::disj_all(variant_checks))))
    }

    fn lower_quant_test(&mut self, kind: QuantKind, bounds: &[Bound], body: &Expr, env: &LowerEnv) -> Option<FdPureTest> {
        if kind == QuantKind::Forall && bounds.len() == 1 {
            if let Some(ag) = self.try_lower_msg_key_agree(&bounds[0], body, env) {
                return Some(ag);
            }
        }
        self.lower_quant_chain(kind, bounds, body, env)
    }

    fn lower_quant_chain(&mut self, kind: QuantKind, bounds: &[Bound], body: &Expr, env: &LowerEnv) -> Option<FdPureTest> {
        let Some((first, rest)) = bounds.split_first() else {
            return self.lower_pure_test(body, env);
        };
        let BoundVars::Many(vs) = &first.vars else { return None };
        let Some((&v, rest_vs)) = vs.split_first() else {
            return self.lower_quant_chain(kind, rest, body, env);
        };
        let next_bounds: Vec<Bound> = if rest_vs.is_empty() {
            rest.to_vec()
        } else {
            let mut nb = vec![Bound { vars: BoundVars::Many(rest_vs.to_vec()), set: first.set.clone() }];
            nb.extend_from_slice(rest);
            nb
        };

        // Case 1: Sym group domain (`\A rm \in RM`, `\E rm \in RM`)
        if let Some(mask) = expr_group_mask(self.domains, self.groups, self.all_keys, &first.set) {
            let inner = env.push_key(v, mask);
            let sub = self.lower_quant_chain(kind, &next_bounds, body, &inner)?;
            return Some(match kind {
                QuantKind::Forall => FdPureTest::All(mask, Box::new(sub)),
                QuantKind::Exists => FdPureTest::ExistsKey(mask, Box::new(sub)),
            });
        }
        // Case 2: Bound k-subset local (`\A ac \in MS`, `\E ac \in MS`)
        if let ExprKind::Local(sl) = &*first.set.kind {
            if let Some((sub_idx, mask)) = env.subset_index(*sl) {
                let inner = env.push_key(v, mask);
                let sub = self.lower_quant_chain(kind, &next_bounds, body, &inner)?;
                return Some(match kind {
                    QuantKind::Forall => FdPureTest::AllSubset(sub_idx, mask, Box::new(sub)),
                    QuantKind::Exists => FdPureTest::SomeSubset(sub_idx, mask, Box::new(sub)),
                });
            }
        }
        // Case 3: Exact k-subset family (`\E MS \in Majority`)
        if kind == QuantKind::Exists {
            if let Some((mask, card)) = exact_k_subset_family(self.program, self.cfg, &first.set, self.groups) {
                let inner = env.push_subset(v, mask);
                let sub = self.lower_quant_chain(kind, &next_bounds, body, &inner)?;
                return Some(FdPureTest::SomeKSubset(mask, card, Box::new(sub)));
            }
        }
        // Case 4: Message set or filtered message set (`\E m \in msgs`, `\E m \in mset`)
        if let Some((ms_id, fl_pred)) = self.match_msg_set_or_filter(&first.set) {
            let ms = &self.schema.msg_sets[ms_id];
            let init_th = (ms.variants.len() == 1).then_some(0);
            let (fl_t, body_th) = if let Some((fl, fp)) = fl_pred {
                let env_fl = env.push_msg(fl, ms_id, init_th);
                let (t, env_after_fl) = self.lower_and_with_env(std::slice::from_ref(fp), &env_fl)?;
                let refined_th = env_after_fl.msg_index(fl).and_then(|(_, _, th)| th);
                (Some(t), refined_th)
            } else {
                (None, init_th)
            };
            let inner = env.push_msg(v, ms_id, body_th);
            let body_t = self.lower_quant_chain(kind, &next_bounds, body, &inner)?;
            let combined = if let Some(fl_t) = fl_t {
                match kind {
                    QuantKind::Forall => FdPureTest::Disj(Box::new(FdPureTest::Neg(Box::new(fl_t))), Box::new(body_t)),
                    QuantKind::Exists => FdPureTest::Conj(Box::new(fl_t), Box::new(body_t)),
                }
            } else {
                body_t
            };
            return Some(match kind {
                QuantKind::Forall => FdPureTest::MsgAll(ms_id, Box::new(combined)),
                QuantKind::Exists => FdPureTest::MsgSome(ms_id, Box::new(combined)),
            });
        }
        // Case 5: Entire remaining quantifier is already a pure key-free leaf.
        // Check this before finite unrolling so nested key-free quantifiers
        // (e.g. `\E a, b, c, d \in Ballot : a + b = c + d`) stay O(1) without unrolling.
        let q = Expr::new(ExprKind::Quant { kind, bounds: bounds.to_vec(), body: body.clone() }, body.span);
        if let Some(leaf) = self.lower_leaf_spec(&q, env) {
            return Some(FdPureTest::Leaf(leaf));
        }
        // Case 6: Small finite key-free constant set (`\E b \in Ballot : ...`) with a
        // key/message-bearing body, bounded by a cumulative expansion budget so nested
        // finite quantifiers cannot exhaust memory.
        if let Some(items) = extract_const_atom_set(self.domains, &first.set) {
            if !items.is_empty() {
                let remaining = MAX_FINITE_QUANT_EXPANSIONS.checked_sub(self.finite_quant_expansions)?;
                if items.len() > remaining {
                    return None;
                }
                self.finite_quant_expansions += items.len();
                let mut branches = Vec::with_capacity(items.len());
                for ca in items {
                    let cid = self.consts.intern_data(ca);
                    let inner = env.push_data(v);
                    let sub = self.lower_quant_chain(kind, &next_bounds, body, &inner)?;
                    branches.push(FdPureTest::BindData(FdDataRef::ConstData(cid), Box::new(sub)));
                }
                return Some(match kind {
                    QuantKind::Forall => FdPureTest::conj_all(branches),
                    QuantKind::Exists => FdPureTest::disj_all(branches),
                });
            }
        }
        None
    }

    /// Match `~\E m \in msgs : m.type = T /\ m.fd_sym = sk /\ m.fd_data = dk` -> `FdPureTest::MsgKeyAbsent`.
    fn try_lower_msg_key_absent(&mut self, inner: &Expr, env: &LowerEnv) -> Option<FdPureTest> {
        let ExprKind::Quant { kind: QuantKind::Exists, bounds, body } = &*inner.kind else {
            return None;
        };
        let [Bound { vars: BoundVars::Many(vs), set }] = bounds.as_slice() else {
            return None;
        };
        let [m_loc] = vs.as_slice() else { return None };
        let mv = variable(set, false)?;
        let ms = self.schema.msg_set_for_var(mv)?;
        let (variant, key_spec, extras) = self.extract_msg_key_filter(ms, *m_loc, body, env)?;
        if !extras.is_empty() {
            return None;
        }
        Some(FdPureTest::MsgKeyAbsent(ms.msg_id, variant.tag_id, key_spec))
    }

    /// Match `\A m \in msgs : (m.type = T /\ m.fd_key = K) => m.val = V` -> `FdPureTest::MsgKeyAgree`.
    fn try_lower_msg_key_agree(&mut self, bound: &Bound, body: &Expr, env: &LowerEnv) -> Option<FdPureTest> {
        let BoundVars::Many(vs) = &bound.vars else { return None };
        let [m_loc] = vs.as_slice() else { return None };
        let mv = variable(&bound.set, false)?;
        let ms = self.schema.msg_set_for_var(mv)?;
        let ExprKind::Builtin { op: B::Implies, args } = &*body.kind else {
            return None;
        };
        let [ante, cons] = args.as_slice() else { return None };
        let (variant, key_spec, extras) = self.extract_msg_key_filter(ms, *m_loc, ante, env)?;
        if !extras.is_empty() {
            return None;
        }
        let vf = variant.val_field.as_ref()?;
        let ExprKind::Builtin { op: B::Eq, args: eq_args } = &*cons.kind else {
            return None;
        };
        let [a, b] = eq_args.as_slice() else { return None };
        let target_val_expr = if is_local_field(a, *m_loc, vf) {
            b
        } else if is_local_field(b, *m_loc, vf) {
            a
        } else {
            return None;
        };
        let val_spec = self.lower_leaf_spec(target_val_expr, env)?;
        Some(FdPureTest::MsgKeyAgree(ms.msg_id, variant.tag_id, key_spec, val_spec))
    }

    /// Extract `(variant, FdKeySpec, remaining_conjuncts)` from a conjunction filtering `m_loc \in ms`.
    /// Each tag, sym-key, and data-key field is consumed at most once; any additional
    /// (conflicting or repeated) equality on the same field is preserved in `remaining_conjuncts`
    /// so `MsgKeyAbsent`/`MsgKeyAgree` decline specialized lowering and `KeyedProj` retains it.
    fn extract_msg_key_filter<'b>(
        &mut self,
        ms: &'a MsgSetSchema,
        m_loc: LocalId,
        pred: &'b Expr,
        env: &LowerEnv,
    ) -> Option<(&'a MsgVariantSchema, FdKeySpec, Vec<&'b Expr>)> {
        let mut conjs = Vec::new();
        collect_and_items(pred, &mut conjs);
        let mut tag_val: Option<ConstAtom> = None;
        let mut tag_idx: Option<usize> = None;
        let mut sym_pinned: HashMap<Arc<str>, FdKeyRef> = HashMap::new();
        let mut data_pinned: HashMap<Arc<str>, FdDataRef> = HashMap::new();
        let mut rest = Vec::new();

        for (i, &c) in conjs.iter().enumerate() {
            if let Some(tf) = &ms.tag_field {
                if let Some(tv) = find_direct_field_const_eq(c, m_loc, tf) {
                    if tag_val.is_none() {
                        tag_val = Some(tv);
                        tag_idx = Some(i);
                    }
                }
            }
        }
        let variant = ms.variant_by_tag(tag_val.as_ref())?;

        for (i, &c) in conjs.iter().enumerate() {
            if tag_idx == Some(i) {
                continue;
            }
            if let Some((fname, rhs)) = match_local_field_eq(c, m_loc) {
                if let Some(ci) = variant.fd_sym_index(&fname) {
                    if let std::collections::hash_map::Entry::Vacant(slot) = sym_pinned.entry(fname) {
                        let (kr, m) = self.lower_key_ref(rhs, env)?;
                        if m != variant.fd_sym_fields[ci].1 {
                            return None;
                        }
                        slot.insert(kr);
                        continue;
                    }
                } else if variant.fd_data_index(&fname).is_some() {
                    if let std::collections::hash_map::Entry::Vacant(slot) = data_pinned.entry(fname) {
                        let dr = self.lower_data_ref(rhs, env)?;
                        slot.insert(dr);
                        continue;
                    }
                }
            }
            rest.push(c);
        }

        let mut sym_keys = Vec::with_capacity(variant.fd_sym_fields.len());
        for (sf, _) in &variant.fd_sym_fields {
            sym_keys.push(sym_pinned.remove(sf)?);
        }
        let mut data_keys = Vec::with_capacity(variant.fd_data_fields.len());
        for df in &variant.fd_data_fields {
            data_keys.push(data_pinned.remove(df)?);
        }
        Some((variant, FdKeySpec { sym_keys, data_keys }, rest))
    }

    /// Lower a choice-bearing value expression (`FDChoiceExpr`).
    pub(super) fn lower_choice_expr(&mut self, e: &Expr, env: &LowerEnv) -> Option<FdChoiceExpr> {
        if let Some(ca) = extract_const_atom(e) {
            return Some(FdChoiceExpr::ConstVal(self.consts.intern_val(ca)));
        }
        if let ExprKind::If { cond, then, els } = &*e.kind {
            if !expr_has_choose(cond) || self.expr_only_has_hoisted_extremums(cond, env) {
                let c = self.lower_pure_test(cond, env)?;
                let y = self.lower_choice_expr(then, env)?;
                let n = self.lower_choice_expr(els, env)?;
                return Some(FdChoiceExpr::Ite(c, Box::new(y), Box::new(n)));
            }
        }
        if let Some((ms_id, tag, target_key, extra_filter)) = self.try_lower_keyed_proj(e, env) {
            self.used_choose = true;
            return Some(FdChoiceExpr::KeyedProj { ms: ms_id, tag, target_key, extra_filter });
        }
        if !expr_has_choose(e) || self.expr_only_has_hoisted_extremums(e, env) {
            return Some(FdChoiceExpr::Pure(self.lower_leaf_spec(e, env)?));
        }
        if env.vals.len() >= 16 {
            return None;
        }
        let fresh = LocalId(u32::MAX - 300 - env.vals.len() as u32);
        let replacement = Expr::new(ExprKind::Local(fresh), e.span);
        if let Some((replaced, ms_id, tag, target_key, extra_filter)) = self.extract_and_replace_inner_keyed_proj(e, &replacement, env) {
            self.used_choose = true;
            let inner_env = env.push_val(fresh);
            let body = self.lower_choice_expr(&replaced, &inner_env)?;
            return Some(FdChoiceExpr::BindKeyedProj { ms: ms_id, tag, target_key, extra_filter, body: Box::new(body) });
        }
        None
    }

    /// Lower a choice-bearing boolean expression (`FDChoiceTest`).
    pub(super) fn lower_choice_test(&mut self, e: &Expr, env: &LowerEnv) -> Option<FdChoiceTest> {
        if !expr_has_choose(e) || self.expr_only_has_hoisted_extremums(e, env) {
            return Some(FdChoiceTest::Pure(self.lower_pure_test(e, env)?));
        }
        match &*e.kind {
            ExprKind::And(es) => {
                let mut items = Vec::with_capacity(es.len());
                for c in es {
                    items.push(self.lower_choice_test(c, env)?);
                }
                Some(FdChoiceTest::conj_all(items))
            }
            ExprKind::Or(es) => {
                let mut items = Vec::with_capacity(es.len());
                for c in es {
                    items.push(self.lower_choice_test(c, env)?);
                }
                Some(items.into_iter().reduce(|a, b| FdChoiceTest::Disj(Box::new(a), Box::new(b))).unwrap())
            }
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
                Some(FdChoiceTest::Neg(Box::new(self.lower_choice_test(&args[0], env)?)))
            }
            ExprKind::If { cond, then, els } if !expr_has_choose(cond) || self.expr_only_has_hoisted_extremums(cond, env) => {
                let c = self.lower_pure_test(cond, env)?;
                let y = self.lower_choice_test(then, env)?;
                let n = self.lower_choice_test(els, env)?;
                Some(FdChoiceTest::Ite(c, Box::new(y), Box::new(n)))
            }
            _ => {
                if env.vals.len() >= 16 {
                    return None;
                }
                let fresh = LocalId(u32::MAX - 300 - env.vals.len() as u32);
                let replacement = Expr::new(ExprKind::Local(fresh), e.span);
                let (replaced, ms_id, tag, target_key, extra_filter) = self.extract_and_replace_inner_keyed_proj(e, &replacement, env)?;
                self.used_choose = true;
                let inner_env = env.push_val(fresh);
                let body = self.lower_choice_test(&replaced, &inner_env)?;
                Some(FdChoiceTest::BindKeyedProj { ms: ms_id, tag, target_key, extra_filter, body: Box::new(body) })
            }
        }
    }

    fn try_lower_keyed_proj(&mut self, e: &Expr, env: &LowerEnv) -> Option<(usize, usize, FdKeySpec, FdPureTest)> {
        let ExprKind::Field { record, field } = &*e.kind else {
            return None;
        };
        let ExprKind::Choose { vars: BoundVars::Many(vs), set: Some(cset), body } = &*record.kind else {
            return None;
        };
        let [m_loc] = vs.as_slice() else { return None };
        let (ms_id, fl_pred) = self.match_msg_set_or_filter(cset)?;
        let ms = &self.schema.msg_sets[ms_id];

        let combined = if let Some((fl, fp)) = fl_pred {
            let fp_ren = super::super::super::sym_groups::subst_local(fp, fl, &Expr::new(ExprKind::Local(*m_loc), fp.span));
            Expr::new(ExprKind::And(vec![fp_ren, body.clone()]), e.span)
        } else {
            body.clone()
        };

        let (variant, key_spec, extra_conjs) = self.extract_msg_key_filter(ms, *m_loc, &combined, env)?;
        if !variant.is_val_field(field) {
            return None;
        }
        let env_m = env.push_msg(*m_loc, ms_id, Some(variant.tag_id));
        let mut extra_tests = Vec::with_capacity(extra_conjs.len());
        for c in extra_conjs {
            extra_tests.push(self.lower_pure_test(c, &env_m)?);
        }
        Some((ms_id, variant.tag_id, key_spec, FdPureTest::conj_all(extra_tests)))
    }

    /// Find the first lowerable inner keyed-FD projection in an unconditional, non-binding
    /// subexpression and replace that exact occurrence with `replacement` in a single pass.
    /// Guarantees discovery and substitution traverse the exact same forms so every hoisting
    /// step strictly reduces the number of `CHOOSE` nodes.
    fn extract_and_replace_inner_keyed_proj(
        &mut self,
        e: &Expr,
        replacement: &Expr,
        env: &LowerEnv,
    ) -> Option<(Expr, usize, usize, FdKeySpec, FdPureTest)> {
        if let Some((ms_id, tag, tk, ef)) = self.try_lower_keyed_proj(e, env) {
            return Some((replacement.clone(), ms_id, tag, tk, ef));
        }
        match &*e.kind {
            ExprKind::Builtin { op, args } if !matches!(op, B::Implies) => {
                for (i, a) in args.iter().enumerate() {
                    if let Some((new_a, ms_id, tag, tk, ef)) = self.extract_and_replace_inner_keyed_proj(a, replacement, env) {
                        let mut new_args = args.clone();
                        new_args[i] = new_a;
                        return Some((Expr::new(ExprKind::Builtin { op: *op, args: new_args }, e.span), ms_id, tag, tk, ef));
                    }
                }
                None
            }
            ExprKind::If { cond, then, els } => {
                // Only hoist from `cond`, which is evaluated unconditionally; `then`/`els`
                // are lowered conditionally once `cond` is choice-free.
                let (new_cond, ms_id, tag, tk, ef) = self.extract_and_replace_inner_keyed_proj(cond, replacement, env)?;
                Some((Expr::new(ExprKind::If { cond: new_cond, then: then.clone(), els: els.clone() }, e.span), ms_id, tag, tk, ef))
            }
            ExprKind::Field { record, field } => {
                let (new_rec, ms_id, tag, tk, ef) = self.extract_and_replace_inner_keyed_proj(record, replacement, env)?;
                Some((Expr::new(ExprKind::Field { record: new_rec, field: field.clone() }, e.span), ms_id, tag, tk, ef))
            }
            ExprKind::Record(fs) => {
                for (i, (_, v)) in fs.iter().enumerate() {
                    if let Some((new_v, ms_id, tag, tk, ef)) = self.extract_and_replace_inner_keyed_proj(v, replacement, env) {
                        let mut new_fs = fs.clone();
                        new_fs[i].1 = new_v;
                        return Some((Expr::new(ExprKind::Record(new_fs), e.span), ms_id, tag, tk, ef));
                    }
                }
                None
            }
            ExprKind::Tuple(es) => {
                for (i, item) in es.iter().enumerate() {
                    if let Some((new_item, ms_id, tag, tk, ef)) = self.extract_and_replace_inner_keyed_proj(item, replacement, env) {
                        let mut new_es = es.clone();
                        new_es[i] = new_item;
                        return Some((Expr::new(ExprKind::Tuple(new_es), e.span), ms_id, tag, tk, ef));
                    }
                }
                None
            }
            ExprKind::SetEnum(es) => {
                for (i, item) in es.iter().enumerate() {
                    if let Some((new_item, ms_id, tag, tk, ef)) = self.extract_and_replace_inner_keyed_proj(item, replacement, env) {
                        let mut new_es = es.clone();
                        new_es[i] = new_item;
                        return Some((Expr::new(ExprKind::SetEnum(new_es), e.span), ms_id, tag, tk, ef));
                    }
                }
                None
            }
            ExprKind::FnApp { func, args } => {
                if let Some((new_f, ms_id, tag, tk, ef)) = self.extract_and_replace_inner_keyed_proj(func, replacement, env) {
                    return Some((Expr::new(ExprKind::FnApp { func: new_f, args: args.clone() }, e.span), ms_id, tag, tk, ef));
                }
                for (i, a) in args.iter().enumerate() {
                    if let Some((new_a, ms_id, tag, tk, ef)) = self.extract_and_replace_inner_keyed_proj(a, replacement, env) {
                        let mut new_args = args.clone();
                        new_args[i] = new_a;
                        return Some((Expr::new(ExprKind::FnApp { func: func.clone(), args: new_args }, e.span), ms_id, tag, tk, ef));
                    }
                }
                None
            }
            _ => None,
        }
    }

    pub(super) fn expr_is_core_key_free(&self, e: &Expr) -> bool {
        self.expr_is_core_key_free_in_env(e, &LowerEnv::default())
    }

    pub(super) fn expr_is_core_key_free_in_env(&self, e: &Expr, env: &LowerEnv) -> bool {
        let mut reads = Vec::new();
        self.validate_leaf_expr(e, env, &mut reads).is_some() && reads.is_empty()
    }

    pub(super) fn expr_mentions_any_local(&self, e: &Expr, set: &BTreeSet<LocalId>) -> bool {
        if let ExprKind::Local(l) = &*e.kind {
            return set.contains(l);
        }
        let mut found = false;
        visit::children(e, &mut |c| found |= self.expr_mentions_any_local(c, set));
        found
    }
}

pub(super) fn is_fd_source_guard(pt: &FdPureTest) -> bool {
    match pt {
        FdPureTest::MsgKeyAbsent(..) | FdPureTest::MsgKeyAgree(..) | FdPureTest::DataNeqConst(..) | FdPureTest::MapEqConst(..) => true,
        FdPureTest::Conj(a, b) => is_fd_source_guard(a) || is_fd_source_guard(b),
        _ => false,
    }
}

fn cfg_val_mentions_keys(v: &CfgValue, all_keys: &BTreeSet<Atom>) -> bool {
    match v {
        CfgValue::ModelValue(mv) => all_keys.contains(&Atom::Model(mv.as_str().into())),
        CfgValue::Str(s) => all_keys.contains(&Atom::Str(s.as_str().into())),
        CfgValue::Set(es) => es.iter().any(|e| cfg_val_mentions_keys(e, all_keys)),
        _ => false,
    }
}

pub(super) fn extract_set_minus_consts(set_expr: &Expr) -> Vec<ConstAtom> {
    let mut out = Vec::new();
    if let ExprKind::Builtin { op: B::SetMinus, args } = &*set_expr.kind {
        if let [_, rhs] = args.as_slice() {
            if let ExprKind::SetEnum(es) = &*rhs.kind {
                for item in es {
                    if let Some(ca) = extract_const_atom(item) {
                        out.push(ca);
                    }
                }
            }
        }
    }
    out
}

pub(super) fn unwrap_unchanged_vars(e: &Expr) -> Option<Vec<VarId>> {
    let ExprKind::Builtin { op: B::Unchanged, args } = &*e.kind else {
        return None;
    };
    let [arg] = args.as_slice() else { return None };
    let mut out = Vec::new();
    collect_unchanged_arg(arg, &mut out)?;
    Some(out)
}

fn collect_unchanged_arg(e: &Expr, out: &mut Vec<VarId>) -> Option<()> {
    match &*e.kind {
        ExprKind::Var(v) => {
            out.push(*v);
            Some(())
        }
        ExprKind::Tuple(es) => {
            for item in es {
                collect_unchanged_arg(item, out)?;
            }
            Some(())
        }
        _ => None,
    }
}

pub(super) fn is_var_identity_eq(t: &Expr, v: VarId) -> bool {
    let ExprKind::Builtin { op: B::Eq, args } = &*t.kind else {
        return false;
    };
    let [a, b] = args.as_slice() else { return false };
    (variable(a, true) == Some(v) && variable(b, false) == Some(v)) || (variable(b, true) == Some(v) && variable(a, false) == Some(v))
}

pub(super) fn extract_except_indices(path: &[ExceptKey]) -> Option<Vec<&Expr>> {
    let mut out = Vec::with_capacity(path.len());
    for step in path {
        let ExceptKey::Index(idxs) = step else { return None };
        let [idx] = idxs.as_slice() else { return None };
        out.push(idx);
    }
    Some(out)
}

fn collect_and_items<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let ExprKind::And(es) = &*e.kind {
        for c in es {
            collect_and_items(c, out);
        }
    } else {
        out.push(e);
    }
}

fn collect_cup_items<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let ExprKind::Builtin { op: B::Cup, args } = &*e.kind {
        if let [a, b] = args.as_slice() {
            collect_cup_items(a, out);
            collect_cup_items(b, out);
            return;
        }
    }
    out.push(e);
}

fn is_local_field(e: &Expr, loc: LocalId, field: &str) -> bool {
    matches!(&*e.kind, ExprKind::Field { record, field: f } if f.as_ref() == field && matches!(&*record.kind, ExprKind::Local(l) if *l == loc))
}

fn match_local_field_eq(e: &Expr, loc: LocalId) -> Option<(Arc<str>, &Expr)> {
    let ExprKind::Builtin { op: B::Eq, args } = &*e.kind else {
        return None;
    };
    let [a, b] = args.as_slice() else { return None };
    for (lhs, rhs) in [(a, b), (b, a)] {
        if let ExprKind::Field { record, field } = &*lhs.kind {
            if matches!(&*record.kind, ExprKind::Local(l) if *l == loc) {
                return Some((field.clone(), rhs));
            }
        }
    }
    None
}

fn find_direct_field_const_eq(e: &Expr, loc: LocalId, field: &str) -> Option<ConstAtom> {
    let (f, rhs) = match_local_field_eq(e, loc)?;
    if f.as_ref() == field {
        extract_const_atom(rhs)
    } else {
        None
    }
}

pub(super) fn find_msg_tag_eq_in_expr(e: &Expr, loc: LocalId, tag_field: &str) -> Option<ConstAtom> {
    if let Some(ca) = find_direct_field_const_eq(e, loc, tag_field) {
        return Some(ca);
    }
    if let ExprKind::And(es) = &*e.kind {
        for c in es {
            if let Some(ca) = find_msg_tag_eq_in_expr(c, loc, tag_field) {
                return Some(ca);
            }
        }
    }
    None
}
