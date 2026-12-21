//! `EXCEPT` path updates, multi-binder function/set comprehensions, and
//! key-free `CHOOSE` expression lowering for `equiv_sym`.

use super::{AtomKind, LowerCtx, Shape};
use crate::hir::*;

impl LowerCtx<'_> {
    pub(super) fn lower_except_expr(
        &mut self,
        base: &Expr,
        updates: &[(Vec<ExceptKey>, Expr)],
        allow_prime: bool,
        in_prime: bool,
    ) -> Option<String> {
        let base_e = self.lower_expr_rec(base, allow_prime, in_prime)?;
        let at_shapes = self.totality.except_at_shapes(base, updates, in_prime, &self.check_env);
        self.lower_except_seq(base_e, updates, &at_shapes, allow_prime, in_prime)
    }

    pub(super) fn lower_set_filter_expr(&mut self, bound: &Bound, pred: &Expr, allow_prime: bool, in_prime: bool) -> Option<String> {
        let dom = self.lower_expr_rec(&bound.set, allow_prime, in_prime)?;
        match &bound.vars {
            BoundVars::Many(ids) if ids.len() == 1 => {
                let ak = self.elem_atom_kind(&bound.set);
                let (elem_shape, dom_origin) = self.totality.bound_elem_info(&bound.set, in_prime, &self.check_env);
                self.with_scope(|scope| {
                    if !scope.totality.is_shape_key_free(&elem_shape) {
                        scope.set_partial_key_free(false);
                    }
                    scope.bind_local_raw(ids[0], ak, elem_shape, dom_origin);
                    let f = scope.lower_form_rec(pred, allow_prime, in_prime, false)?;
                    scope.charge(format!("(Expr.setFilter {dom} {f})"))
                })
            }
            BoundVars::Tuple(ids) => {
                let elem_shapes = self.totality.prove_tuple_set_arity(&bound.set, ids.len(), in_prime, &self.check_env)?;
                self.with_scope(|scope| {
                    if !elem_shapes.iter().all(|s| scope.totality.is_shape_key_free(s)) {
                        scope.set_partial_key_free(false);
                    }
                    scope.push_temp();
                    let f =
                        scope.bind_tuple_for_form(ids, &elem_shapes, 0, |ctx| ctx.lower_form_rec(pred, allow_prime, in_prime, false))?;
                    scope.charge(format!("(Expr.setFilter {dom} {f})"))
                })
            }
            _ => None,
        }
    }

    pub(super) fn lower_choose_expr(
        &mut self,
        vars: &BoundVars,
        set: Option<&Expr>,
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
    ) -> Option<String> {
        let s = set?;
        if self.recheck_choose_key_free {
            self.totality.check_choose_key_free_at(vars, Some(s), body, allow_prime, in_prime, &self.check_env)?;
        }
        let (elem_shape, dom_origin) = self.totality.bound_elem_info(s, in_prime, &self.check_env);
        if !self.totality.is_shape_key_free(&elem_shape) {
            return None;
        }
        let dom = self.lower_expr_rec(s, allow_prime, in_prime)?;
        match vars {
            BoundVars::Many(ids) if ids.len() == 1 => {
                let ak = self.elem_atom_kind(s);
                let pred =
                    self.with_local_slot(ids[0], ak, elem_shape, dom_origin, |ctx| ctx.lower_form_rec(body, allow_prime, in_prime, false))?;
                self.charge(format!("(Expr.chooseKeyFree {dom} {pred})"))
            }
            BoundVars::Tuple(ids) => {
                let elem_shapes = self.totality.prove_tuple_set_arity(s, ids.len(), in_prime, &self.check_env)?;
                let pred = self.with_temp_local(|ctx| {
                    ctx.bind_tuple_for_form(ids, &elem_shapes, 0, |ctx| ctx.lower_form_rec(body, allow_prime, in_prime, false))
                })?;
                self.charge(format!("(Expr.chooseKeyFree {dom} {pred})"))
            }
            _ => None,
        }
    }

    fn lower_except_seq(
        &mut self,
        base: String,
        updates: &[(Vec<ExceptKey>, Expr)],
        at_shapes: &[Shape],
        allow_prime: bool,
        in_prime: bool,
    ) -> Option<String> {
        if updates.is_empty() {
            return Some(base);
        }
        let (path, rhs) = &updates[0];
        let rest = &updates[1..];
        let at_shape = at_shapes.first().cloned();
        let rest_shapes = if at_shapes.is_empty() { at_shapes } else { &at_shapes[1..] };
        let result = self.with_temp_local(|ctx| {
            let upd = ctx.lower_except_path(0, path, rhs, at_shape, allow_prime, in_prime)?;
            ctx.lower_except_seq(upd, rest, rest_shapes, allow_prime, in_prime)
        })?;
        Some(format!("(Expr.letBind {base} {result})"))
    }

    fn lower_except_key(&mut self, key: &ExceptKey, allow_prime: bool, in_prime: bool) -> Option<String> {
        match key {
            ExceptKey::Field(name) => {
                let fid = self.str_atom_id(name)?;
                Some(format!("(Expr.atom {fid})"))
            }
            ExceptKey::Index(args) if args.len() == 1 => self.lower_expr_rec(&args[0], allow_prime, in_prime),
            ExceptKey::Index(args) => {
                let items: Vec<_> = args.iter().map(|a| self.lower_expr_rec(a, allow_prime, in_prime)).collect::<Option<_>>()?;
                Some(format!("(Expr.seqLit [{}])", items.join(", ")))
            }
        }
    }

    fn lower_except_path(
        &mut self,
        target_depth: usize,
        path: &[ExceptKey],
        rhs: &Expr,
        at_shape: Option<Shape>,
        allow_prime: bool,
        in_prime: bool,
    ) -> Option<String> {
        if path.is_empty() {
            return None;
        }
        if self.check_env.is_partial_key_free() && path.len() >= 2 {
            let target_slot = self.locals.len() - 1 - target_depth;
            return self.with_scope(|scope| {
                let mut hoisted_keys = Vec::with_capacity(path.len());
                let mut key_slots = Vec::with_capacity(path.len());
                for k in path {
                    let ke = scope.lower_except_key(k, allow_prime, in_prime)?;
                    hoisted_keys.push(ke);
                    key_slots.push(scope.push_temp());
                }
                let mut acc = scope.lower_except_path_hoisted(target_slot, &key_slots, rhs, at_shape, allow_prime, in_prime)?;
                for ke in hoisted_keys.into_iter().rev() {
                    acc = scope.charge(format!("(Expr.letBind {ke} {acc})"))?;
                }
                Some(acc)
            });
        }
        let key_e = self.lower_except_key(&path[0], allow_prime, in_prime)?;
        let body = self.with_temp_local(|ctx| {
            let target_ref = format!("(Expr.localVar {})", target_depth + 1);
            if path.len() == 1 {
                let r = ctx.with_at_local_shape(at_shape, |ctx| ctx.lower_expr_rec(rhs, allow_prime, in_prime))?;
                Some(format!("(Expr.except {target_ref} (Expr.localVar 0) {r})"))
            } else {
                let s = ctx.with_temp_local(|ctx| ctx.lower_except_path(0, &path[1..], rhs, at_shape, allow_prime, in_prime))?;
                Some(format!("(Expr.except {target_ref} (Expr.localVar 0) {s})"))
            }
        })?;
        self.charge(format!("(Expr.letBind {key_e} {body})"))
    }

    fn lower_except_path_hoisted(
        &mut self,
        target_slot: usize,
        key_slots: &[usize],
        rhs: &Expr,
        at_shape: Option<Shape>,
        allow_prime: bool,
        in_prime: bool,
    ) -> Option<String> {
        let target_depth = self.locals.len() - 1 - target_slot;
        let key_depth = self.locals.len() - 1 - key_slots[0];
        let target_ref = format!("(Expr.localVar {target_depth})");
        let key_ref = format!("(Expr.localVar {key_depth})");
        if key_slots.len() == 1 {
            let r = self.with_at_local_shape(at_shape, |ctx| ctx.lower_expr_rec(rhs, allow_prime, in_prime))?;
            self.charge(format!("(Expr.except {target_ref} {key_ref} {r})"))
        } else {
            let s = self.with_scope(|scope| {
                let sub_target_slot = scope.push_temp();
                scope.lower_except_path_hoisted(sub_target_slot, &key_slots[1..], rhs, at_shape, allow_prime, in_prime)
            })?;
            self.charge(format!("(Expr.except {target_ref} {key_ref} {s})"))
        }
    }

    pub(super) fn lower_fn_construct(&mut self, bounds: &[Bound], body: &Expr, allow_prime: bool, in_prime: bool) -> Option<String> {
        if bounds.len() == 1 {
            let b = &bounds[0];
            match &b.vars {
                BoundVars::Many(ids) if ids.len() == 1 => {
                    let dom = self.lower_expr_rec(&b.set, allow_prime, in_prime)?;
                    let ak = self.elem_atom_kind(&b.set);
                    let (elem_shape, dom_origin) = self.totality.bound_elem_info(&b.set, in_prime, &self.check_env);
                    return self.with_scope(|scope| {
                        if !scope.totality.is_shape_key_free(&elem_shape) {
                            scope.set_partial_key_free(false);
                        }
                        scope.bind_local_raw(ids[0], ak, elem_shape, dom_origin);
                        let eb = scope.lower_expr_rec(body, allow_prime, in_prime)?;
                        scope.charge(format!("(Expr.fnConstruct {dom} {eb})"))
                    });
                }
                BoundVars::Tuple(ids) => {
                    let elem_shapes = self.totality.prove_tuple_set_arity(&b.set, ids.len(), in_prime, &self.check_env)?;
                    let dom = self.lower_expr_rec(&b.set, allow_prime, in_prime)?;
                    return self.with_scope(|scope| {
                        if !elem_shapes.iter().all(|s| scope.totality.is_shape_key_free(s)) {
                            scope.set_partial_key_free(false);
                        }
                        scope.push_temp();
                        let eb =
                            scope.bind_tuple_expr_step(ids, &elem_shapes, 0, 0, |ctx| ctx.lower_expr_rec(body, allow_prime, in_prime))?;
                        scope.charge(format!("(Expr.fnConstruct {dom} {eb})"))
                    });
                }
                _ => {}
            }
        }
        let mut doms = Vec::new();
        let mut vars: Vec<(BoundVars, Vec<Shape>)> = Vec::new();
        let mut all_key_free = true;
        for b in bounds {
            let d = self.lower_expr_rec(&b.set, allow_prime, in_prime)?;
            match &b.vars {
                BoundVars::Many(ids) => {
                    let (es, _) = self.totality.bound_elem_info(&b.set, in_prime, &self.check_env);
                    all_key_free &= self.totality.is_shape_key_free(&es);
                    for &id in ids {
                        doms.push(d.clone());
                        vars.push((BoundVars::Many(vec![id]), vec![es.clone()]));
                    }
                }
                BoundVars::Tuple(ids) => {
                    let elem_shapes = self.totality.prove_tuple_set_arity(&b.set, ids.len(), in_prime, &self.check_env)?;
                    all_key_free &= elem_shapes.iter().all(|s| self.totality.is_shape_key_free(s));
                    doms.push(d);
                    vars.push((BoundVars::Tuple(ids.clone()), elem_shapes));
                }
            }
        }
        let cart = self.charge(format!("(Expr.cartesian [{}])", doms.join(", ")))?;
        self.with_scope(|scope| {
            if !all_key_free {
                scope.set_partial_key_free(false);
            }
            scope.push_temp();
            let eb = scope.bind_fn_multi(&vars, 0, 0, body, allow_prime, in_prime)?;
            scope.charge(format!("(Expr.fnConstruct {cart} {eb})"))
        })
    }

    fn bind_fn_multi(
        &mut self,
        vars: &[(BoundVars, Vec<Shape>)],
        idx: usize,
        tuple_depth: usize,
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
    ) -> Option<String> {
        if idx == vars.len() {
            return self.lower_expr_rec(body, allow_prime, in_prime);
        }
        let one_based = self.int_expr((idx + 1) as i128);
        let proj = format!("(Expr.fnApp (Expr.localVar {tuple_depth}) {one_based})");
        match &vars[idx].0 {
            BoundVars::Many(ids) if ids.len() == 1 => {
                let inner = self.with_local_slot(ids[0], AtomKind::Unknown, vars[idx].1[0].clone(), None, |ctx| {
                    ctx.bind_fn_multi(vars, idx + 1, tuple_depth + 1, body, allow_prime, in_prime)
                })?;
                self.charge(format!("(Expr.letBind {proj} {inner})"))
            }
            BoundVars::Tuple(ids) => {
                let inner = self.with_temp_local(|ctx| {
                    ctx.bind_tuple_expr_step(ids, &vars[idx].1, 0, 0, |ctx| {
                        ctx.bind_fn_multi(vars, idx + 1, tuple_depth + 1 + ids.len(), body, allow_prime, in_prime)
                    })
                })?;
                self.charge(format!("(Expr.letBind {proj} {inner})"))
            }
            _ => None,
        }
    }

    pub(super) fn lower_set_map(&mut self, expr: &Expr, bounds: &[Bound], allow_prime: bool, in_prime: bool) -> Option<String> {
        let hoist = self.check_env.is_partial_key_free() && bounds.len() >= 2;
        self.with_scope(|scope| {
            let mut hoisted_exprs = Vec::new();
            let mut bound_slots: Vec<Option<usize>> = Vec::with_capacity(bounds.len());
            if hoist {
                for b in bounds {
                    let e = scope.lower_expr_rec(&b.set, allow_prime, in_prime)?;
                    hoisted_exprs.push(e);
                    bound_slots.push(Some(scope.push_temp()));
                }
            } else {
                bound_slots.resize(bounds.len(), None);
            }
            let mut flat: Vec<(&Expr, BoundVars, Option<usize>)> = Vec::new();
            for (b, slot) in bounds.iter().zip(bound_slots) {
                match &b.vars {
                    BoundVars::Many(ids) => {
                        for &id in ids {
                            flat.push((&b.set, BoundVars::Many(vec![id]), slot));
                        }
                    }
                    BoundVars::Tuple(ids) => flat.push((&b.set, BoundVars::Tuple(ids.clone()), slot)),
                }
            }
            if flat.is_empty() {
                return None;
            }
            let mut acc = scope.lower_set_map_step(expr, &flat, allow_prime, in_prime)?;
            for e in hoisted_exprs.into_iter().rev() {
                acc = scope.charge(format!("(Expr.letBind {e} {acc})"))?;
            }
            Some(acc)
        })
    }

    fn lower_set_map_step(
        &mut self,
        expr: &Expr,
        flat: &[(&Expr, BoundVars, Option<usize>)],
        allow_prime: bool,
        in_prime: bool,
    ) -> Option<String> {
        let (set, vars, hoisted_slot) = &flat[0];
        let dom = match hoisted_slot {
            Some(slot) => {
                let depth = self.locals.len() - 1 - slot;
                format!("(Expr.localVar {depth})")
            }
            None => self.lower_expr_rec(set, allow_prime, in_prime)?,
        };
        let is_last = flat.len() == 1;
        let mapped = match vars {
            BoundVars::Many(ids) if ids.len() == 1 => {
                let ak = self.elem_atom_kind(set);
                let (elem_shape, dom_origin) = self.totality.bound_elem_info(set, in_prime, &self.check_env);
                self.with_scope(|scope| {
                    if !scope.totality.is_shape_key_free(&elem_shape) {
                        scope.set_partial_key_free(false);
                    }
                    scope.bind_local_raw(ids[0], ak, elem_shape, dom_origin);
                    let inner = if is_last {
                        scope.lower_expr_rec(expr, allow_prime, in_prime)?
                    } else {
                        scope.lower_set_map_step(expr, &flat[1..], allow_prime, in_prime)?
                    };
                    scope.charge(format!("(Expr.setMap {dom} {inner})"))
                })?
            }
            BoundVars::Tuple(ids) => {
                let elem_shapes = self.totality.prove_tuple_set_arity(set, ids.len(), in_prime, &self.check_env)?;
                self.with_scope(|scope| {
                    if !elem_shapes.iter().all(|s| scope.totality.is_shape_key_free(s)) {
                        scope.set_partial_key_free(false);
                    }
                    scope.push_temp();
                    let inner = scope.bind_tuple_expr_step(ids, &elem_shapes, 0, 0, |ctx| {
                        if is_last {
                            ctx.lower_expr_rec(expr, allow_prime, in_prime)
                        } else {
                            ctx.lower_set_map_step(expr, &flat[1..], allow_prime, in_prime)
                        }
                    })?;
                    scope.charge(format!("(Expr.setMap {dom} {inner})"))
                })?
            }
            _ => return None,
        };
        if is_last {
            Some(mapped)
        } else {
            self.charge(format!("(Expr.union {mapped})"))
        }
    }
}
