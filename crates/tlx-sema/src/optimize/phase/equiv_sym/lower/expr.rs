//! Core value expression (`Expr`), recursive operator, sequence, and fold
//! lowering for `equiv_sym`.
//!
//! `EXCEPT` paths and multi-binder comprehensions live in [`super::comprehension`];
//! constant sets, `k`-subsets, set/bag builtins, and atom classification live in
//! [`super::sets`].

use super::{AtomKey, AtomKind, LowerCtx};
use crate::optimize::phase::sym_norm::{classify_ac_op, is_chooses_first_lambda, RecOpKind};
use crate::{builtins::Builtin as B, hir::*};

impl LowerCtx<'_> {
    pub(super) fn lower_expr_rec(&mut self, e: &Expr, allow_prime: bool, in_prime: bool) -> Option<String> {
        if self.subgroup_generators.is_some()
            && self.int_groups_mask() != 0
            && !matches!(
                &*e.kind,
                ExprKind::Num(_)
                    | ExprKind::Bool(_)
                    | ExprKind::Str(_)
                    | ExprKind::Decimal(_)
                    | ExprKind::Var(_)
                    | ExprKind::Local(_)
                    | ExprKind::At
                    | ExprKind::Const(_)
                    | ExprKind::CfgLiteral(_)
                    | ExprKind::SetEnum(_)
            )
        {
            if let Some(s) = self.try_lower_subgroup_const(e, true) {
                return Some(s);
            }
        }
        if let Some(s) = self.with_used_groups_rollback(|ctx| ctx.lower_expr_rec_inner(e, allow_prime, in_prime)) {
            return Some(s);
        }
        if self.subgroup_generators.is_some() {
            self.try_lower_subgroup_const(e, false)
        } else {
            self.try_lower_key_free_const(e)
        }
    }

    fn lower_expr_rec_inner(&mut self, e: &Expr, allow_prime: bool, in_prime: bool) -> Option<String> {
        self.bump()?;
        match &*e.kind {
            ExprKind::Num(n) => Some(self.int_expr(*n)),
            ExprKind::Str(s) => {
                let id = self.str_atom_id(s)?;
                Some(format!("(Expr.atom {id})"))
            }
            ExprKind::Bool(b) => {
                let id = self.atom_id(AtomKey::Bool(*b));
                Some(format!("(Expr.atom {id})"))
            }
            ExprKind::Decimal(d) => {
                let id = self.atom_id(AtomKey::Decimal(d.clone()));
                Some(format!("(Expr.atom {id})"))
            }
            ExprKind::Var(v) => {
                let idx = self.var_lean_idx(*v)?;
                let vt = self.state_var_term(idx);
                if in_prime {
                    Some(format!("(Expr.primeVar {vt})"))
                } else {
                    Some(format!("(Expr.var {vt})"))
                }
            }
            ExprKind::Local(l) => {
                let idx = self.lookup_local(*l)?;
                Some(format!("(Expr.localVar {idx})"))
            }
            ExprKind::At => {
                let idx = self.lookup_at()?;
                Some(format!("(Expr.localVar {idx})"))
            }
            ExprKind::Const(cid) => {
                let val = *self.consts.get(cid)?;
                self.lower_cfg_value(val)
            }
            ExprKind::CfgLiteral(val) => self.lower_cfg_value(val),
            ExprKind::Tuple(es) => {
                let items: Vec<_> = es.iter().map(|x| self.lower_expr_rec(x, allow_prime, in_prime)).collect::<Option<_>>()?;
                Some(format!("(Expr.seqLit [{}])", items.join(", ")))
            }
            ExprKind::SetEnum(es) => self.lower_set_enum(e, es, allow_prime, in_prime),
            ExprKind::Record(fields) => {
                let mut pairs = Vec::with_capacity(fields.len());
                for (name, val) in fields {
                    let fid = self.str_atom_id(name)?;
                    let ev = self.lower_expr_rec(val, allow_prime, in_prime)?;
                    pairs.push(format!("({fid}, {ev})"));
                }
                Some(format!("(Expr.recLit [{}])", pairs.join(", ")))
            }
            ExprKind::Field { record, field } => {
                let rec = self.lower_expr_rec(record, allow_prime, in_prime)?;
                let fid = self.str_atom_id(field)?;
                Some(format!("(Expr.fnApp {rec} (Expr.atom {fid}))"))
            }
            ExprKind::FnApp { func, args } => {
                let f = self.lower_expr_rec(func, allow_prime, in_prime)?;
                let arg = if args.len() == 1 {
                    self.lower_expr_rec(&args[0], allow_prime, in_prime)?
                } else {
                    let items: Vec<_> = args.iter().map(|a| self.lower_expr_rec(a, allow_prime, in_prime)).collect::<Option<_>>()?;
                    format!("(Expr.seqLit [{}])", items.join(", "))
                };
                Some(format!("(Expr.fnApp {f} {arg})"))
            }
            ExprKind::Except { base, updates } => self.lower_except_expr(base, updates, allow_prime, in_prime),
            ExprKind::FnConstruct { bounds, body } => self.lower_fn_construct(bounds, body, allow_prime, in_prime),
            ExprKind::SetFilter { bound, pred } => self.lower_set_filter_expr(bound, pred, allow_prime, in_prime),
            ExprKind::SetMap { expr, bounds } => self.lower_set_map(expr, bounds, allow_prime, in_prime),
            ExprKind::FnSet { domain, range } => {
                let d = self.lower_expr_rec(domain, allow_prime, in_prime)?;
                let r = self.lower_expr_rec(range, allow_prime, in_prime)?;
                Some(format!("(Expr.fnSet {d} {r})"))
            }
            ExprKind::RecordSet(fields) => {
                let mut pairs = Vec::with_capacity(fields.len());
                for (name, set) in fields {
                    let fid = self.str_atom_id(name)?;
                    let es = self.lower_expr_rec(set, allow_prime, in_prime)?;
                    pairs.push(format!("({fid}, {es})"));
                }
                Some(format!("(Expr.recSet [{}])", pairs.join(", ")))
            }
            ExprKind::If { cond, then, els } => self.lower_if_expr(cond, then, els, allow_prime, in_prime),
            ExprKind::Case { arms, other } => self.lower_case("Expr.ite", arms, other.as_ref(), allow_prime, in_prime, |ctx, body| {
                ctx.lower_expr_rec(body, allow_prime, in_prime)
            }),
            ExprKind::Choose { vars, set, body } => self.lower_choose_expr(vars, set.as_ref(), body, allow_prime, in_prime),
            ExprKind::Apply { op: OpRef::Def(id), args } => self.lower_rec_apply(*id, args, allow_prime, in_prime),
            ExprKind::And(_) | ExprKind::Or(_) | ExprKind::Quant { .. } => {
                let f = self.lower_form_rec(e, allow_prime, in_prime, false)?;
                Some(format!("(Expr.ofForm {f})"))
            }
            ExprKind::Builtin { op, args } => self.lower_builtin_expr(e, *op, args, allow_prime, in_prime),
            _ => None,
        }
    }

    fn lower_if_expr(&mut self, cond: &Expr, then: &Expr, els: &Expr, allow_prime: bool, in_prime: bool) -> Option<String> {
        let c = self.lower_form_rec(cond, allow_prime, in_prime, false)?;
        self.with_scope(|scope| {
            scope.apply_positive_fact_at(cond, in_prime);
            let y = scope.lower_expr_rec(then, allow_prime, in_prime)?;
            scope.reset_check_env_to_entry();
            scope.apply_negative_fact_at(cond, in_prime);
            let n = scope.lower_expr_rec(els, allow_prime, in_prime)?;
            scope.charge(format!("(Expr.ite {c} {y} {n})"))
        })
    }

    fn lower_rec_apply(&mut self, id: DefId, args: &[Expr], allow_prime: bool, in_prime: bool) -> Option<String> {
        match (self.totality.rec_op_kind(id), args) {
            (Some(RecOpKind::FixSet), [init, step_lam]) => {
                let ExprKind::Lambda { params, body } = &*step_lam.kind else { return None };
                let [s_var] = params.as_slice() else { return None };
                let (bound, acc_shape) = self.totality.fix_set_bound(init, *s_var, body, allow_prime, in_prime, &self.check_env)?;
                let e_init = self.lower_expr_rec(init, allow_prime, in_prime)?;
                let e_step = self
                    .with_local_slot(*s_var, AtomKind::Unknown, acc_shape, None, |ctx| ctx.lower_expr_rec(body, allow_prime, in_prime))?;
                self.charge(format!("(Expr.fixSet {bound} {e_init} {e_step})"))
            }
            (Some(RecOpKind::IterRec), [init, step_lam]) => {
                let ExprKind::Lambda { params, body } = &*step_lam.kind else { return None };
                let [x_var] = params.as_slice() else { return None };
                let ExprKind::If { cond, then, els } = &*body.kind else { return None };
                let (fuel, _, body_env) =
                    self.totality.iter_rec_info(init, *x_var, cond, then, els, allow_prime, in_prime, &self.check_env)?;
                let e_init = self.lower_expr_rec(init, allow_prime, in_prime)?;
                self.with_scope(|scope| {
                    scope.replace_check_env(body_env);
                    scope.push_local_slot_only(*x_var, AtomKind::Unknown);
                    let e_cond = scope.lower_form_rec(cond, allow_prime, in_prime, false)?;
                    let saved = scope.snapshot_check_env();
                    scope.apply_positive_fact_at(cond, in_prime);
                    let e_step = scope.lower_expr_rec(then, allow_prime, in_prime)?;
                    scope.replace_check_env(saved);
                    scope.apply_negative_fact_at(cond, in_prime);
                    let e_base = scope.lower_expr_rec(els, allow_prime, in_prime)?;
                    scope.charge(format!("(Expr.iterRec {fuel} {e_init} {e_cond} {e_step} {e_base})"))
                })
            }
            (Some(RecOpKind::LetRec), [init, step_lam]) => {
                let ExprKind::Lambda { params, body } = &*step_lam.kind else { return None };
                let [x_var] = params.as_slice() else { return None };
                let (fuel, _, body_env) = self.totality.let_rec_info(id, init, *x_var, body, allow_prime, in_prime, &self.check_env)?;
                let e_init = self.lower_expr_rec(init, allow_prime, in_prime)?;
                self.with_scope(|scope| {
                    scope.set_active_rec(id);
                    scope.replace_check_env(body_env);
                    scope.push_local_slot_only(*x_var, AtomKind::Unknown);
                    let e_body = scope.lower_expr_rec(body, allow_prime, in_prime)?;
                    scope.charge(format!("(Expr.letRec {fuel} {e_init} {e_body})"))
                })
            }
            (Some(RecOpKind::LetRec), [arg]) if self.active_rec == Some(id) => {
                let e_arg = self.lower_expr_rec(arg, allow_prime, in_prime)?;
                self.charge(format!("(Expr.recCall {e_arg})"))
            }
            _ => None,
        }
    }

    fn lower_builtin_expr(&mut self, e: &Expr, op: B, args: &[Expr], allow_prime: bool, in_prime: bool) -> Option<String> {
        match (op, args) {
            (B::Prime, [arg]) => {
                if !allow_prime || in_prime {
                    return None;
                }
                self.lower_expr_rec(arg, allow_prime, true)
            }
            (B::Boolean, []) => {
                let t = self.atom_id(AtomKey::Bool(true));
                let f = self.atom_id(AtomKey::Bool(false));
                Some(format!("(Expr.setEnum [(Expr.atom {t}), (Expr.atom {f})])"))
            }
            (B::Domain, [f]) => {
                let ef = self.lower_expr_rec(f, allow_prime, in_prime)?;
                Some(format!("(Expr.domain {ef})"))
            }
            (B::ColonGt, [k, v]) => {
                let ek = self.lower_expr_rec(k, allow_prime, in_prime)?;
                let ev = self.lower_expr_rec(v, allow_prime, in_prime)?;
                Some(format!("(Expr.colonGt {ek} {ev})"))
            }
            (B::AtAt, [f, g]) => {
                let ef = self.lower_expr_rec(f, allow_prime, in_prime)?;
                let eg = self.lower_expr_rec(g, allow_prime, in_prime)?;
                Some(format!("(Expr.atAt {ef} {eg})"))
            }
            (B::Cup | B::Cap | B::SetMinus | B::Union | B::Subset | B::KSubset | B::Times | B::Cardinality, _) => {
                self.lower_set_builtin(op, args, allow_prime, in_prime)
            }
            (B::Len | B::Head | B::Tail | B::Append | B::Concat | B::SubSeq | B::SelectSeq, _) => {
                self.lower_seq_builtin(op, args, allow_prime, in_prime)
            }
            (
                B::FoldSet
                | B::FoldFunction
                | B::FoldFunctionOnSet
                | B::MapThenFoldSet
                | B::FoldSeq
                | B::FoldLeft
                | B::FoldRight
                | B::FoldLeftDomain
                | B::FoldRightDomain,
                _,
            ) => self.lower_fold_builtin(op, args, allow_prime, in_prime),
            (
                B::EmptyBag
                | B::SetToBag
                | B::BagToSet
                | B::CopiesIn
                | B::BagCup
                | B::BagDiff
                | B::BagUnion
                | B::BagCardinality
                | B::BagOfAll
                | B::FoldBag,
                _,
            ) => self.lower_bag_builtin(op, args, allow_prime, in_prime),
            (B::Plus | B::Minus | B::Mul | B::Div | B::Mod | B::Pow | B::Gcd, [a, b]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                let id = self.atom_op_id(op.name());
                Some(format!("(Expr.atomOp {id} [{ea}, {eb}])"))
            }
            (B::Neg | B::Atoi, [a]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let id = self.atom_op_id(op.name());
                Some(format!("(Expr.atomOp {id} [{ea}])"))
            }
            (B::DotDot, [a, b]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                let id = self.atom_set_op_id("..");
                Some(format!("(Expr.atomSetOp {id} [{ea}, {eb}])"))
            }
            (B::SetMax | B::SetMin, [s]) => {
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                let id = self.atom_set_agg_id(op.name());
                Some(format!("(Expr.atomSetAgg {id} {es})"))
            }
            (B::TLCEval, [a]) => self.lower_expr_rec(a, allow_prime, in_prime),
            (
                B::Not
                | B::Implies
                | B::Equiv
                | B::Eq
                | B::Neq
                | B::In
                | B::NotIn
                | B::SubsetEq
                | B::Lt
                | B::Le
                | B::Gt
                | B::Ge
                | B::IsFiniteSet
                | B::IsInjective
                | B::IsABag
                | B::BagIn
                | B::SqSubseteq,
                _,
            ) => {
                let f = self.lower_form_rec(e, allow_prime, in_prime, false)?;
                Some(format!("(Expr.ofForm {f})"))
            }
            _ => None,
        }
    }

    fn lower_seq_builtin(&mut self, op: B, args: &[Expr], allow_prime: bool, in_prime: bool) -> Option<String> {
        match (op, args) {
            (B::Len, [s]) => {
                if !self.totality.is_definitely_seq(s, in_prime, &self.check_env) {
                    return None;
                }
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                Some(format!("(Expr.len {es})"))
            }
            (B::Head, [s]) => {
                if !self.totality.is_definitely_seq(s, in_prime, &self.check_env) {
                    return None;
                }
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                Some(format!("(Expr.head {es})"))
            }
            (B::Tail, [s]) => {
                if !self.totality.is_definitely_seq(s, in_prime, &self.check_env) {
                    return None;
                }
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                Some(format!("(Expr.tail {es})"))
            }
            (B::Append, [s, elem]) => {
                if !self.totality.is_definitely_seq(s, in_prime, &self.check_env) {
                    return None;
                }
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                let ee = self.lower_expr_rec(elem, allow_prime, in_prime)?;
                Some(format!("(Expr.append {es} {ee})"))
            }
            (B::Concat, [a, b]) => {
                if !self.totality.is_definitely_seq(a, in_prime, &self.check_env)
                    || !self.totality.is_definitely_seq(b, in_prime, &self.check_env)
                {
                    return None;
                }
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                Some(format!("(Expr.concat {ea} {eb})"))
            }
            (B::SubSeq, [s, lo, hi]) => {
                if !self.totality.is_definitely_seq(s, in_prime, &self.check_env) {
                    return None;
                }
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                let elo = self.lower_expr_rec(lo, allow_prime, in_prime)?;
                let ehi = self.lower_expr_rec(hi, allow_prime, in_prime)?;
                Some(format!("(Expr.subseq {es} {elo} {ehi})"))
            }
            (B::SelectSeq, [s, lam]) => {
                if !self.totality.is_definitely_seq(s, in_prime, &self.check_env) {
                    return None;
                }
                let ExprKind::Lambda { params, body } = &*lam.kind else { return None };
                let [p] = params.as_slice() else { return None };
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                let elem_shape = self.totality.bound_elem_info(s, in_prime, &self.check_env).0;
                let pred = self.with_local_slot(*p, AtomKind::Unknown, elem_shape, None, |ctx| {
                    ctx.lower_form_rec(body, allow_prime, in_prime, false)
                })?;
                self.charge(format!("(Expr.selectSeq {es} {pred})"))
            }
            _ => None,
        }
    }

    fn lower_fold_builtin(&mut self, op: B, args: &[Expr], allow_prime: bool, in_prime: bool) -> Option<String> {
        match (op, args) {
            (B::FoldSet, [op_lam, base, set]) => {
                let ac = classify_ac_op(op_lam)?;
                let es = self.lower_expr_rec(set, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(base, allow_prime, in_prime)?;
                self.charge(format!("(Expr.foldSetAC {} {es} {eb} (Expr.localVar 0))", ac.lean_ctor()))
            }
            (B::FoldFunction, [op_lam, base, fun]) => self.lower_fold_function(op_lam, base, fun, allow_prime, in_prime),
            (B::FoldFunctionOnSet, [op_lam, base, fun, indices]) => {
                let ac = classify_ac_op(op_lam)?;
                let efun = self.lower_expr_rec(fun, allow_prime, in_prime)?;
                let (eidx, eb) = self.with_temp_local(|ctx| {
                    let eidx = ctx.lower_expr_rec(indices, allow_prime, in_prime)?;
                    let eb = ctx.lower_expr_rec(base, allow_prime, in_prime)?;
                    Some((eidx, eb))
                })?;
                self.charge(format!(
                    "(Expr.letBind {efun} (Expr.foldSetAC {} {eidx} {eb} (Expr.fnApp (Expr.localVar 1) (Expr.localVar 0))))",
                    ac.lean_ctor()
                ))
            }
            (B::MapThenFoldSet, [op_lam, base, f_lam, choose_lam, set, ..]) if args.len() == 5 || args.len() == 6 => {
                let ac = classify_ac_op(op_lam)?;
                if !is_chooses_first_lambda(choose_lam) {
                    return None;
                }
                let ExprKind::Lambda { params, body } = &*f_lam.kind else { return None };
                let [p] = params.as_slice() else { return None };
                let es = self.lower_expr_rec(set, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(base, allow_prime, in_prime)?;
                let ak = self.elem_atom_kind(set);
                let (elem_shape, dom_origin) = self.totality.bound_elem_info(set, in_prime, &self.check_env);
                let ef = self.with_local_slot(*p, ak, elem_shape, dom_origin, |ctx| ctx.lower_expr_rec(body, allow_prime, in_prime))?;
                self.charge(format!("(Expr.foldSetAC {} {es} {eb} {ef})", ac.lean_ctor()))
            }
            (B::FoldSeq, [op_lam, base, seq]) => {
                if self.totality.is_definitely_seq(seq, in_prime, &self.check_env) {
                    self.lower_seq_fold(false, false, false, op_lam, base, seq, allow_prime, in_prime)
                } else {
                    self.lower_fold_function(op_lam, base, seq, allow_prime, in_prime)
                }
            }
            (B::FoldLeft, [op_lam, base, seq]) => self.lower_seq_fold(false, false, true, op_lam, base, seq, allow_prime, in_prime),
            (B::FoldRight, [op_lam, seq, base]) => self.lower_seq_fold(true, false, false, op_lam, base, seq, allow_prime, in_prime),
            (B::FoldLeftDomain, [op_lam, base, seq]) => self.lower_seq_fold(false, true, true, op_lam, base, seq, allow_prime, in_prime),
            (B::FoldRightDomain, [op_lam, seq, base]) => self.lower_seq_fold(true, true, false, op_lam, base, seq, allow_prime, in_prime),
            _ => None,
        }
    }

    fn lower_fold_function(&mut self, op_lam: &Expr, base: &Expr, fun: &Expr, allow_prime: bool, in_prime: bool) -> Option<String> {
        let ac = classify_ac_op(op_lam)?;
        let efun = self.lower_expr_rec(fun, allow_prime, in_prime)?;
        let eb = self.with_temp_local(|ctx| ctx.lower_expr_rec(base, allow_prime, in_prime))?;
        self.charge(format!(
            "(Expr.letBind {efun} (Expr.foldSetAC {} (Expr.domain (Expr.localVar 0)) {eb} (Expr.fnApp (Expr.localVar 1) (Expr.localVar 0))))",
            ac.lean_ctor()
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_seq_fold(
        &mut self,
        right: bool,
        on_domain: bool,
        acc_first: bool,
        op_lam: &Expr,
        base: &Expr,
        seq: &Expr,
        allow_prime: bool,
        in_prime: bool,
    ) -> Option<String> {
        if !self.totality.is_definitely_seq(seq, in_prime, &self.check_env) {
            return None;
        }
        let ExprKind::Lambda { params, body } = &*op_lam.kind else { return None };
        let [p0, p1] = params.as_slice() else { return None };
        let eseq = self.lower_expr_rec(seq, allow_prime, in_prime)?;
        let ebase = self.lower_expr_rec(base, allow_prime, in_prime)?;
        let (acc_param, item_param) = if acc_first { (*p0, *p1) } else { (*p1, *p0) };
        let (acc_shape, item_shape) =
            self.totality.seq_fold_body_shapes(op_lam, base, seq, on_domain, acc_first, in_prime, &self.check_env);
        let dom_origin = on_domain.then(|| (seq.clone(), in_prime));
        let item_ak = if on_domain { AtomKind::Atom } else { AtomKind::Unknown };
        // Push `acc` first (`localVar 1`) and `x` second (`localVar 0`), matching `push (push env acc) x`.
        self.with_scope(|scope| {
            scope.bind_local_raw(acc_param, AtomKind::Unknown, acc_shape, None);
            scope.bind_local_raw(item_param, item_ak, item_shape, dom_origin);
            let estep = scope.lower_expr_rec(body, allow_prime, in_prime)?;
            scope.charge(format!("(Expr.foldSeq {right} {on_domain} {eseq} {ebase} {estep})"))
        })
    }
}
