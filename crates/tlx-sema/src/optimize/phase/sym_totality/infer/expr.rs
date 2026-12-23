//! Abstract expression shape synthesis for `TotalityChecker`.

use std::collections::BTreeMap;

use super::super::super::sym_norm::{classify_ac_op, is_chooses_first_lambda, AcOpKind, RecOpKind};
use super::super::narrow::expr_mentions_free_at;
use super::super::shape::*;
use super::super::{CheckEnv, ConstInfo, Shape, TotalityChecker, MAX_I32_U32};
use crate::{builtins::Builtin as B, hir::*, visit};

pub(in crate::optimize::phase::sym_totality) fn collect_rec_call_args(id: DefId, e: &Expr, out: &mut Vec<Expr>) {
    if let ExprKind::Apply { op: OpRef::Def(d), args } = &*e.kind {
        if *d == id {
            if args.len() == 1 {
                out.push(args[0].clone());
                collect_rec_call_args(id, &args[0], out);
            }
            return;
        }
    }
    visit::children(e, &mut |c| collect_rec_call_args(id, c, out));
}

impl<'a> TotalityChecker<'a> {
    pub(crate) fn infer_expr_shape(&self, e: &Expr, in_prime: bool, env: &CheckEnv) -> Shape {
        let mut steps = super::super::MAX_STEPS;
        self.infer_expr(e, in_prime, &self.var_shapes, env, &mut steps)
    }

    pub(crate) fn var_shapes(&self) -> &[Shape] {
        &self.var_shapes
    }

    pub(crate) fn disable_choose_folds(&mut self) {
        self.allow_choose_folds = None;
    }

    pub(in crate::optimize::phase::sym_totality) fn infer_expr(
        &self,
        e: &Expr,
        in_prime: bool,
        vars: &[Shape],
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Shape {
        let _scope = self.inference_work.enter(*steps);
        if *steps == 0 || !self.inference_work.step() {
            *steps = 0;
            return Shape::Top;
        }
        *steps -= 1;
        if let Some((_, _, ov)) = env.expr_overrides.iter().rev().find(|(oe, op, _)| expr_alpha_eq(e, in_prime, oe, *op)) {
            return ov.clone();
        }
        if matches!(&*e.kind, ExprKind::Builtin { op: B::AtAt, .. } | ExprKind::Case { other: None, .. }) {
            if let Some(sh) = self.try_closed_const_shape(e) {
                return sh;
            }
        }
        let sh = self.infer_expr_kind(e, in_prime, vars, env, steps);
        if self.inference_work.exceeded() {
            *steps = 0;
            return Shape::Top;
        }
        if self.subgroup_generators.is_some()
            && !matches!(
                &*e.kind,
                ExprKind::Var(_) | ExprKind::Local(_) | ExprKind::Bool(_) | ExprKind::Num(_) | ExprKind::Str(_) | ExprKind::CfgLiteral(_)
            )
            && shape_contains_top(&sh)
        {
            if let Some(exact) = self.try_closed_const_shape(e) {
                return exact;
            }
        }
        sh
    }

    fn infer_expr_kind(&self, e: &Expr, in_prime: bool, vars: &[Shape], env: &CheckEnv, steps: &mut usize) -> Shape {
        match &*e.kind {
            ExprKind::Bool(_) => Shape::Bool,
            ExprKind::Num(n) => i32::try_from(*n).map_or(Shape::Top, |k| Shape::Int(Some((k, k)))),
            ExprKind::Str(s) => self.str_atom_shape(s),
            ExprKind::CfgLiteral(v) => self.cfg_value_shape(v),
            ExprKind::Var(v) => {
                if let Some(ov) = env.var_overrides.get(&(*v, in_prime)) {
                    return ov.clone();
                }
                vars.get(v.idx()).cloned().unwrap_or(Shape::Top)
            }
            ExprKind::Local(l) => {
                if let Some(s) = env.locals.get(l) {
                    return s.clone();
                }
                if self.allow_choose_folds.is_some_and(|fv| fv.contains_key(l)) {
                    return Shape::Int(None);
                }
                Shape::Top
            }
            ExprKind::At => env.at_shape.clone().unwrap_or(Shape::Top),
            ExprKind::Const(c) => match self.consts.get(c) {
                Some(ConstInfo::Value(v)) => self.cfg_value_shape(v),
                Some(ConstInfo::Builtin(op)) => {
                    let b = Expr::new(ExprKind::Builtin { op: *op, args: vec![] }, e.span);
                    self.infer_expr(&b, false, vars, &CheckEnv::default(), steps)
                }
                Some(ConstInfo::Subst(def_id)) => match &self.program.defs[def_id.idx()].kind {
                    DefKind::Op(body) => self.infer_expr(body, false, vars, &CheckEnv::default(), steps),
                    _ => Shape::Top,
                },
                None => Shape::Top,
            },
            ExprKind::And(_) | ExprKind::Or(_) | ExprKind::Quant { .. } => Shape::Bool,
            ExprKind::Tuple(es) => Shape::tuple(es.iter().map(|x| self.infer_expr(x, in_prime, vars, env, steps)).collect()),
            ExprKind::Record(fs) => {
                let mut map = BTreeMap::new();
                for (name, val) in fs {
                    map.insert(name.clone(), self.infer_expr(val, in_prime, vars, env, steps));
                }
                Shape::record(map)
            }
            ExprKind::Field { record, field } => {
                let rs = self.infer_expr(record, in_prime, vars, env, steps);
                field_of_shape(&rs, field)
            }
            ExprKind::SetEnum(es) => self.infer_set_enum(e, es, in_prime, vars, env, steps),
            ExprKind::SetFilter { bound, pred } => {
                let (elem, finite, max_card) = self.infer_set_info(&bound.set, in_prime, vars, env, steps);
                let elem = self.narrow_filter_elem(bound, pred, &elem, in_prime, vars, env);
                Shape::Set { elem: Box::new(elem), finite, max_card }
            }
            ExprKind::SetMap { expr, bounds } => self.infer_set_map(expr, bounds, in_prime, vars, env, steps),
            ExprKind::FnConstruct { bounds, body } => self.infer_fn_construct(e, bounds, body, in_prime, vars, env, steps),
            ExprKind::FnApp { func, args } => self.infer_fn_app(func, args, in_prime, vars, env, steps),
            ExprKind::Except { base, updates } => self.infer_except(base, updates, in_prime, vars, env, steps),
            ExprKind::If { cond, then, els } => {
                let mut t_env = env.clone();
                self.apply_fact_with_vars(cond, true, in_prime, vars, &mut t_env);
                if self.inference_work.exceeded() {
                    return Shape::Top;
                }
                let a = self.infer_expr(then, in_prime, vars, &t_env, steps);
                if self.inference_work.exceeded() {
                    return Shape::Top;
                }
                let mut e_env = env.clone();
                self.apply_fact_with_vars(cond, false, in_prime, vars, &mut e_env);
                if self.inference_work.exceeded() {
                    return Shape::Top;
                }
                let b = self.infer_expr(els, in_prime, vars, &e_env, steps);
                join_shape(&a, &b)
            }
            ExprKind::Case { arms, other } => {
                let mut rem_env = env.clone();
                let mut acc = Shape::Bottom;
                for (cond, body) in arms {
                    let mut arm_env = rem_env.clone();
                    self.apply_fact_with_vars(cond, true, in_prime, vars, &mut arm_env);
                    if self.inference_work.exceeded() {
                        return Shape::Top;
                    }
                    if !arm_env.unreachable {
                        let s = self.infer_expr(body, in_prime, vars, &arm_env, steps);
                        if self.inference_work.exceeded() {
                            return Shape::Top;
                        }
                        acc = join_shape(&acc, &s);
                    }
                    self.apply_fact_with_vars(cond, false, in_prime, vars, &mut rem_env);
                    if self.inference_work.exceeded() {
                        return Shape::Top;
                    }
                }
                match other {
                    Some(o) => {
                        if !rem_env.unreachable {
                            let s = self.infer_expr(o, in_prime, vars, &rem_env, steps);
                            acc = join_shape(&acc, &s);
                        }
                        acc
                    }
                    None if !arms.is_empty() && rem_env.unreachable => acc,
                    None => Shape::Top,
                }
            }
            ExprKind::FnSet { domain, range } => {
                let (d, df, dc) = self.infer_set_info(domain, in_prime, vars, env, steps);
                let (r, rf, rc) = self.infer_set_info(range, in_prime, vars, env, steps);
                let exact_dom = self.is_exact_static_set(domain);
                let card = dc.and_then(|dn| rc.and_then(|rn| rn.checked_pow(dn)).map(|p| p.max(1))).filter(|&v| v <= MAX_I32_U32);
                Shape::Set {
                    elem: Box::new(Shape::Func { dom: Box::new(d), exact_dom, range: Box::new(r), max_dom: dc }),
                    finite: df && rf,
                    max_card: card,
                }
            }
            ExprKind::RecordSet(fs) => {
                let mut map = BTreeMap::new();
                let mut finite = true;
                let mut card: Option<u32> = Some(1);
                for (name, set) in fs {
                    let (elem, f, c) = self.infer_set_info(set, in_prime, vars, env, steps);
                    finite &= f;
                    map.insert(name.clone(), elem);
                    card = card.and_then(|a| c.and_then(|b| a.checked_mul(b))).filter(|&v| v <= MAX_I32_U32);
                }
                Shape::Set { elem: Box::new(Shape::record(map)), finite, max_card: card }
            }
            ExprKind::Choose { vars: cvars, set, body } => self.infer_choose(cvars, set.as_ref(), body, in_prime, vars, env, steps),
            ExprKind::Apply { op: OpRef::Def(id), args } => self.infer_rec_apply(*id, args, in_prime, vars, env, steps),
            ExprKind::Builtin { op, args } => self.infer_builtin(*op, args, in_prime, vars, env, steps),
            _ => Shape::Top,
        }
    }

    fn infer_set_enum(&self, e: &Expr, es: &[Expr], in_prime: bool, vars: &[Shape], env: &CheckEnv, steps: &mut usize) -> Shape {
        if let Some(gi) = self.exact_int_group_set_expr(es) {
            return Shape::Set {
                elem: Box::new(Shape::IntKey { groups: 1u16 << gi }),
                finite: true,
                max_card: u32::try_from(self.groups[gi].int_keys.len()).ok(),
            };
        }
        if self.subgroup_generators.is_some() {
            if let Some(sh) = self.try_closed_const_shape(e) {
                return sh;
            }
        }
        let mut elem = Shape::Bottom;
        for x in es {
            let s = self.infer_expr(x, in_prime, vars, env, steps);
            elem = join_shape(&elem, &s);
        }
        Shape::Set { elem: Box::new(elem), finite: true, max_card: u32::try_from(es.len()).ok() }
    }

    fn infer_set_map(&self, expr: &Expr, bounds: &[Bound], in_prime: bool, vars: &[Shape], env: &CheckEnv, steps: &mut usize) -> Shape {
        let mut local_env = env.clone();
        let mut finite = true;
        let mut card: Option<u32> = Some(1);
        for b in bounds {
            let (elem, f, c) = self.infer_set_info(&b.set, in_prime, vars, &local_env, steps);
            finite &= f;
            let count = match &b.vars {
                BoundVars::Many(ids) => {
                    for &id in ids {
                        local_env.bind_local(id, elem.clone(), None);
                    }
                    ids.len()
                }
                BoundVars::Tuple(ids) => {
                    if let Some(parts) = extract_exact_tuple_arity(&elem, ids.len()) {
                        for (&id, p) in ids.iter().zip(parts) {
                            local_env.bind_local(id, p, None);
                        }
                    } else {
                        for &id in ids {
                            local_env.bind_local(id, Shape::Top, None);
                        }
                    }
                    1
                }
            };
            for _ in 0..count {
                card = card.and_then(|a| c.and_then(|b| a.checked_mul(b))).filter(|&v| v <= MAX_I32_U32);
            }
        }
        let elem = self.infer_expr(expr, in_prime, vars, &local_env, steps);
        let card = tighten_card(card, shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32);
        Shape::Set { elem: Box::new(elem), finite, max_card: card }
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_fn_construct(
        &self,
        e: &Expr,
        bounds: &[Bound],
        body: &Expr,
        in_prime: bool,
        vars: &[Shape],
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Shape {
        let mut local_env = env.clone();
        let mut doms = Vec::new();
        let mut max_dom: Option<u32> = Some(1);
        for b in bounds {
            let (elem, _, c) = self.infer_set_info(&b.set, in_prime, vars, &local_env, steps);
            match &b.vars {
                BoundVars::Many(ids) => {
                    for &id in ids {
                        local_env.bind_local(id, elem.clone(), None);
                        doms.push(elem.clone());
                        max_dom = max_dom.and_then(|a| c.and_then(|b| a.checked_mul(b))).filter(|&v| v <= MAX_I32_U32);
                    }
                }
                BoundVars::Tuple(ids) => {
                    if let Some(parts) = extract_exact_tuple_arity(&elem, ids.len()) {
                        for (&id, p) in ids.iter().zip(parts) {
                            local_env.bind_local(id, p, None);
                        }
                    } else {
                        for &id in ids {
                            local_env.bind_local(id, Shape::Top, None);
                        }
                    }
                    doms.push(elem);
                    max_dom = max_dom.and_then(|a| c.and_then(|b| a.checked_mul(b))).filter(|&v| v <= MAX_I32_U32);
                }
            }
        }
        let exact_dom = bounds.iter().all(|b| self.is_exact_static_set(&b.set));
        let empty_dom = max_dom == Some(0) || doms.iter().any(|d| matches!(d, Shape::Bottom));
        let dom = if empty_dom {
            Shape::Bottom
        } else if doms.len() == 1 {
            doms.pop().unwrap()
        } else {
            Shape::tuple(doms)
        };
        let range = if empty_dom { Shape::Bottom } else { self.infer_expr(body, in_prime, vars, &local_env, steps) };
        if !empty_dom && matches!(range, Shape::Bottom | Shape::Top) {
            if let Some(sh) = self.try_closed_const_shape(e) {
                return sh;
            }
        }
        Shape::Func { dom: Box::new(dom), exact_dom, range: Box::new(range), max_dom }
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_fn_app(&self, func: &Expr, args: &[Expr], in_prime: bool, vars: &[Shape], env: &CheckEnv, steps: &mut usize) -> Shape {
        if let Some(key) = fn_app_place(func, args, in_prime) {
            if let Some(ov) = env.fn_app_overrides.get(&key) {
                return ov.clone();
            }
        }
        let fs = self.infer_expr(func, in_prime, vars, env, steps);
        if args.len() == 1 {
            if let ExprKind::Str(field) = &*args[0].kind {
                if let Shape::Record(_) = &fs {
                    return field_of_shape(&fs, field);
                }
            }
            if let Shape::Tuple(ts) = &fs {
                if let Shape::Int(Some((lo, hi))) = self.infer_expr(&args[0], in_prime, vars, env, steps) {
                    if lo >= 1 && (hi as usize) <= ts.len() {
                        let mut out = Shape::Bottom;
                        for item in &ts[(lo as usize - 1)..(hi as usize)] {
                            out = join_shape(&out, item);
                        }
                        return out;
                    }
                }
            }
        }
        let mut base = fn_app_range(&fs);
        if args.len() == 1 {
            if let Some(tsh) = self.acyclic_pointer_target(func, &args[0], in_prime, env) {
                base = narrow_shape(&base, &tsh);
            }
        }
        self.refine_flagged_fn_app(func, args, in_prime, env, base)
    }

    fn infer_except(
        &self,
        base: &Expr,
        updates: &[(Vec<ExceptKey>, Expr)],
        in_prime: bool,
        vars: &[Shape],
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Shape {
        let mut cur = self.infer_expr(base, in_prime, vars, env, steps);
        for (ui, (path, rhs)) in updates.iter().enumerate() {
            if let Some(ExceptKey::Index(ixs)) = path.first() {
                let key_shape = if ixs.len() == 1 {
                    self.infer_expr(&ixs[0], in_prime, vars, env, steps)
                } else {
                    Shape::tuple(ixs.iter().map(|ix| self.infer_expr(ix, in_prime, vars, env, steps)).collect())
                };
                if except_key_provably_absent(&cur, &key_shape, self.groups) {
                    continue;
                }
            }
            let old_at = self.except_old_at_shape_with_flags(base, &cur, path, in_prime, env, ui == 0);
            let mut rhs_env = env.clone();
            rhs_env.enter_except_rhs(old_at);
            let val = self.infer_expr(rhs, in_prime, vars, &rhs_env, steps);
            cur = apply_except_shape(&cur, path, &val);
        }
        cur
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_choose(
        &self,
        cvars: &BoundVars,
        set: Option<&Expr>,
        body: &Expr,
        in_prime: bool,
        vars: &[Shape],
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Shape {
        if let Some(fv) = self.allow_choose_folds {
            if let BoundVars::Many(ids) = cvars {
                if ids.len() == 1 && fv.contains_key(&ids[0]) {
                    if let Some(s) = set {
                        let (elem, finite, max_card) = self.infer_set_info(s, in_prime, vars, env, steps);
                        if finite {
                            if let Some(n) = max_card {
                                let mut local_env = env.clone();
                                local_env.bind_local(ids[0], elem, None);
                                if !expr_mentions_free_at(s) {
                                    local_env.proven_members.push((Expr::new(ExprKind::Local(ids[0]), s.span), s.clone(), in_prime));
                                }
                                if let Shape::Int(Some((lo, hi))) = self.infer_expr(body, in_prime, vars, &local_env, steps) {
                                    if let (Ok(min_neg), Ok(max_pos)) = (
                                        i32::try_from(i128::from(n) * i128::from(lo.min(0))),
                                        i32::try_from(i128::from(n) * i128::from(hi.max(0))),
                                    ) {
                                        return Shape::Int(Some((min_neg, max_pos)));
                                    }
                                }
                            }
                        }
                    }
                    return Shape::Int(None);
                }
            }
            if let Some(s) = set {
                return self.infer_set_elem(s, in_prime, vars, env, steps);
            }
        }
        if let Some(s) = set {
            let (elem, finite, _) = self.infer_set_info(s, in_prime, vars, env, steps);
            if finite && shape_is_key_free(&elem) {
                return elem;
            }
        }
        Shape::Top
    }

    fn infer_rec_apply(&self, id: DefId, args: &[Expr], in_prime: bool, vars: &[Shape], env: &CheckEnv, steps: &mut usize) -> Shape {
        match self.rec_ops.get(&id) {
            Some(RecOpKind::FixSet) if args.len() == 2 => {
                let ExprKind::Lambda { params, body: step } = &*args[1].kind else { return Shape::Top };
                let [s_var] = params.as_slice() else { return Shape::Top };
                let (mut elem, finite, mut card) = self.infer_set_info(&args[0], in_prime, vars, env, steps);
                if !finite || *steps == 0 {
                    return Shape::Top;
                }
                let mut converged = false;
                for _ in 0..8 {
                    let mut local_env = env.clone();
                    local_env.bind_local(*s_var, Shape::Set { elem: Box::new(elem.clone()), finite: true, max_card: card }, None);
                    let (se, sf, sc) = self.infer_set_info(step, in_prime, vars, &local_env, steps);
                    if !sf || *steps == 0 {
                        return Shape::Top;
                    }
                    let joined = cap_shape(join_shape(&elem, &se));
                    let next_card = shape_universe_size(&joined, self.groups)
                        .or_else(|| card.and_then(|a| sc.and_then(|b| a.checked_add(b))))
                        .filter(|&v| v <= MAX_I32_U32);
                    if joined == elem && next_card == card {
                        converged = true;
                        break;
                    }
                    elem = joined;
                    card = next_card;
                }
                if !converged {
                    return Shape::Top;
                }
                Shape::Set { elem: Box::new(elem), finite: true, max_card: card }
            }
            Some(RecOpKind::IterRec) if args.len() == 2 => {
                let ExprKind::Lambda { params, body } = &*args[1].kind else { return Shape::Top };
                let [x_var] = params.as_slice() else { return Shape::Top };
                let ExprKind::If { cond, then: step, els: base } = &*body.kind else { return Shape::Top };
                let init_sh = self.infer_expr(&args[0], in_prime, vars, env, steps);
                let mut cur = init_sh.clone();
                let mut acc = Shape::Bottom;
                for _ in 0..16 {
                    if *steps == 0 || self.inference_work.exceeded() {
                        return Shape::Top;
                    }
                    let mut local_env = env.clone();
                    local_env.bind_local(*x_var, cur.clone(), None);
                    let mut e_env = local_env.clone();
                    self.apply_fact_with_vars(cond, false, in_prime, vars, &mut e_env);
                    if self.inference_work.exceeded() {
                        return Shape::Top;
                    }
                    if !e_env.unreachable {
                        let b = self.infer_expr(base, in_prime, vars, &e_env, steps);
                        acc = cap_shape(join_shape(&acc, &b));
                    }
                    let mut t_env = local_env.clone();
                    self.apply_fact_with_vars(cond, true, in_prime, vars, &mut t_env);
                    if self.inference_work.exceeded() {
                        return Shape::Top;
                    }
                    if t_env.unreachable {
                        return acc;
                    }
                    let next = self.infer_expr(step, in_prime, vars, &t_env, steps);
                    if matches!(next, Shape::Bottom) {
                        return acc;
                    }
                    cur = next;
                }
                // Widening fallback for dynamic acyclic map walks (soundness is still
                // strictly enforced by `TotalityChecker::compute_iter_rec_info`).
                let mut widened = init_sh;
                for _ in 0..4 {
                    if *steps == 0 || self.inference_work.exceeded() {
                        return Shape::Top;
                    }
                    let mut local_env = env.clone();
                    local_env.bind_local(*x_var, widened.clone(), None);
                    let mut t_env = local_env.clone();
                    self.apply_fact_with_vars(cond, true, in_prime, vars, &mut t_env);
                    if self.inference_work.exceeded() {
                        return Shape::Top;
                    }
                    let next = if t_env.unreachable { Shape::Bottom } else { self.infer_expr(step, in_prime, vars, &t_env, steps) };
                    let joined = cap_shape(join_shape(&widened, &next));
                    if joined == widened {
                        let mut e_env = local_env;
                        self.apply_fact_with_vars(cond, false, in_prime, vars, &mut e_env);
                        if self.inference_work.exceeded() {
                            return Shape::Top;
                        }
                        if e_env.unreachable {
                            return acc;
                        }
                        let b = self.infer_expr(base, in_prime, vars, &e_env, steps);
                        return cap_shape(join_shape(&acc, &b));
                    }
                    widened = joined;
                }
                Shape::Top
            }
            Some(RecOpKind::LetRec) if args.len() == 2 => {
                let ExprKind::Lambda { params, body } = &*args[1].kind else { return Shape::Top };
                let [x_var] = params.as_slice() else { return Shape::Top };
                let mut x_sh = self.infer_expr(&args[0], in_prime, vars, env, steps);
                let mut rec_args = Vec::new();
                collect_rec_call_args(id, body, &mut rec_args);
                for _ in 0..4 {
                    if *steps == 0 {
                        return Shape::Top;
                    }
                    let mut local_env = env.clone();
                    local_env.bind_local(*x_var, x_sh.clone(), None);
                    let mut next_x = x_sh.clone();
                    for ra in &rec_args {
                        let a = self.infer_expr(ra, in_prime, vars, &local_env, steps);
                        next_x = cap_shape(join_shape(&next_x, &a));
                    }
                    if next_x == x_sh {
                        break;
                    }
                    x_sh = next_x;
                }
                let mut ret = Shape::Bottom;
                for _ in 0..4 {
                    if *steps == 0 {
                        return Shape::Top;
                    }
                    let mut local_env = env.clone();
                    local_env.bind_local(*x_var, x_sh.clone(), None);
                    local_env.active_rec = Some((id, super::super::env::RecArgGuard::Shape(x_sh.clone()), ret.clone()));
                    let out = self.infer_expr(body, in_prime, vars, &local_env, steps);
                    let next_ret = cap_shape(join_shape(&ret, &out));
                    if next_ret == ret {
                        return ret;
                    }
                    ret = next_ret;
                }
                ret
            }
            Some(RecOpKind::LetRec) if args.len() == 1 => match &env.active_rec {
                Some((rid, _, ret)) if *rid == id => ret.clone(),
                _ => Shape::Top,
            },
            _ => Shape::Top,
        }
    }

    fn infer_builtin(&self, op: B, args: &[Expr], in_prime: bool, vars: &[Shape], env: &CheckEnv, steps: &mut usize) -> Shape {
        match (op, args) {
            (B::Prime, [a]) => self.infer_expr(a, true, vars, env, steps),
            (B::TLCEval, [a]) => self.infer_expr(a, in_prime, vars, env, steps),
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
                | B::IsInjective,
                _,
            ) => Shape::Bool,
            (
                B::Boolean
                | B::Nat
                | B::Int
                | B::StringSet
                | B::DotDot
                | B::Cup
                | B::Cap
                | B::SetMinus
                | B::Subset
                | B::KSubset
                | B::Union
                | B::Times
                | B::Seq
                | B::Domain
                | B::Cardinality,
                _,
            ) => self.infer_set_builtin(op, args, in_prime, vars, env, steps),
            (B::Len | B::Append | B::Concat | B::Head | B::Tail | B::SubSeq | B::SelectSeq | B::ColonGt | B::AtAt, _) => {
                self.infer_seq_or_fn_builtin(op, args, in_prime, vars, env, steps)
            }
            (B::Plus, [a, b]) => {
                arith_bin_shape(self.infer_expr(a, in_prime, vars, env, steps), self.infer_expr(b, in_prime, vars, env, steps), arith_add)
            }
            (B::Minus, [a, b]) => {
                arith_bin_shape(self.infer_expr(a, in_prime, vars, env, steps), self.infer_expr(b, in_prime, vars, env, steps), arith_sub)
            }
            (B::Mul, [a, b]) => {
                arith_bin_shape(self.infer_expr(a, in_prime, vars, env, steps), self.infer_expr(b, in_prime, vars, env, steps), arith_mul)
            }
            (B::Neg, [a]) => match self.infer_expr(a, in_prime, vars, env, steps) {
                Shape::Int(Some((lo, hi))) => arith_neg(lo, hi).map_or(Shape::Int(None), |b| Shape::Int(Some(b))),
                Shape::Int(None) => Shape::Int(None),
                _ => Shape::Top,
            },
            (B::Div, [a, b]) => arith_bin_shape(
                self.infer_expr(a, in_prime, vars, env, steps),
                self.infer_expr(b, in_prime, vars, env, steps),
                arith_div_pos,
            ),
            (B::Mod, [a, b]) => arith_bin_shape(
                self.infer_expr(a, in_prime, vars, env, steps),
                self.infer_expr(b, in_prime, vars, env, steps),
                arith_mod_pos,
            ),
            (B::Pow, [a, b]) => {
                arith_bin_shape(self.infer_expr(a, in_prime, vars, env, steps), self.infer_expr(b, in_prime, vars, env, steps), arith_pow)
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
            ) => self.infer_fold_builtin(op, args, in_prime, vars, env, steps),
            _ => self.infer_bag_builtin(op, args, in_prime, vars, env, steps).unwrap_or(Shape::Top),
        }
    }

    fn infer_set_builtin(&self, op: B, args: &[Expr], in_prime: bool, vars: &[Shape], env: &CheckEnv, steps: &mut usize) -> Shape {
        match (op, args) {
            (B::Boolean, []) => Shape::Set { elem: Box::new(Shape::Bool), finite: true, max_card: Some(2) },
            (B::Nat, []) => Shape::Set { elem: Box::new(Shape::Int(Some((0, i32::MAX)))), finite: false, max_card: None },
            (B::Int, []) => Shape::Set { elem: Box::new(Shape::Int(None)), finite: false, max_card: None },
            (B::StringSet, []) => {
                Shape::Set { elem: Box::new(Shape::Str { groups: self.str_groups_mask(), unmoved: None }), finite: false, max_card: None }
            }
            (B::DotDot, [a, b]) => {
                let sa = self.infer_expr(a, in_prime, vars, env, steps);
                let sb = self.infer_expr(b, in_prime, vars, env, steps);
                match (sa, sb) {
                    (Shape::Int(Some((al, ah))), Shape::Int(Some((_bl, bh)))) => {
                        let max_card =
                            if bh < al { Some(0) } else { u32::try_from(bh as i128 - al as i128 + 1).ok().filter(|&v| v <= MAX_I32_U32) };
                        let elem = if bh < al { Shape::Bottom } else { Shape::Int(Some((al, bh.max(ah)))) };
                        Shape::Set { elem: Box::new(elem), finite: true, max_card }
                    }
                    _ => Shape::Set { elem: Box::new(Shape::Int(None)), finite: true, max_card: None },
                }
            }
            (B::Cup, [a, b]) => {
                let (ea, fa, ca) = self.infer_set_info(a, in_prime, vars, env, steps);
                let (eb, fb, cb) = self.infer_set_info(b, in_prime, vars, env, steps);
                let card = ca.and_then(|x| cb.and_then(|y| x.checked_add(y))).filter(|&v| v <= MAX_I32_U32);
                Shape::Set { elem: Box::new(join_shape(&ea, &eb)), finite: fa && fb, max_card: card }
            }
            (B::Cap, [a, b]) => {
                let (ea, fa, ca) = self.infer_set_info(a, in_prime, vars, env, steps);
                let (eb, fb, cb) = self.infer_set_info(b, in_prime, vars, env, steps);
                let card = min_opt_u32(ca, cb);
                Shape::Set { elem: Box::new(join_shape(&ea, &eb)), finite: fa || fb, max_card: card }
            }
            (B::SetMinus, [a, _]) => {
                let (ea, fa, ca) = self.infer_set_info(a, in_prime, vars, env, steps);
                Shape::Set { elem: Box::new(ea), finite: fa, max_card: ca }
            }
            (B::Subset, [a]) | (B::KSubset, [_, a]) => {
                let (ea, fa, ca) = self.infer_set_info(a, in_prime, vars, env, steps);
                let card = ca.and_then(|n| (n <= 30).then(|| 1u32 << n));
                Shape::Set { elem: Box::new(Shape::Set { elem: Box::new(ea), finite: fa, max_card: ca }), finite: fa, max_card: card }
            }
            (B::Union, [a]) => {
                let (outer, of, oc) = self.infer_set_info(a, in_prime, vars, env, steps);
                match outer {
                    Shape::Set { elem, finite, max_card } => {
                        let card = oc.and_then(|x| max_card.and_then(|y| x.checked_mul(y))).filter(|&v| v <= MAX_I32_U32);
                        Shape::Set { elem, finite: of && finite, max_card: card }
                    }
                    Shape::Bottom => Shape::Set { elem: Box::new(Shape::Bottom), finite: true, max_card: Some(0) },
                    _ => Shape::Top,
                }
            }
            (B::Times, es) if es.len() >= 2 => {
                let mut parts = Vec::with_capacity(es.len());
                let mut finite = true;
                let mut card: Option<u32> = Some(1);
                for x in es {
                    let (e, f, c) = self.infer_set_info(x, in_prime, vars, env, steps);
                    finite &= f;
                    parts.push(e);
                    card = card.and_then(|a| c.and_then(|b| a.checked_mul(b))).filter(|&v| v <= MAX_I32_U32);
                }
                Shape::Set { elem: Box::new(Shape::tuple(parts)), finite, max_card: card }
            }
            (B::Seq, [a]) => {
                let elem = self.infer_set_elem(a, in_prime, vars, env, steps);
                Shape::Set { elem: Box::new(Shape::Seq { elem: Box::new(elem), min_len: 0, max_len: None }), finite: false, max_card: None }
            }
            (B::Domain, [f]) => domain_of_shape(&self.infer_expr(f, in_prime, vars, env, steps)),
            (B::Cardinality, [s]) => {
                let (elem, _, c) = self.infer_set_info(s, in_prime, vars, env, steps);
                match c.or_else(|| shape_universe_size(&elem, self.groups)) {
                    Some(m) if m <= MAX_I32_U32 => Shape::Int(Some((0, m as i32))),
                    _ => Shape::Int(None),
                }
            }
            _ => Shape::Top,
        }
    }

    fn infer_seq_or_fn_builtin(&self, op: B, args: &[Expr], in_prime: bool, vars: &[Shape], env: &CheckEnv, steps: &mut usize) -> Shape {
        match (op, args) {
            (B::Len, [s]) => match self.infer_expr(s, in_prime, vars, env, steps) {
                Shape::Bottom => Shape::Bottom,
                Shape::Tuple(ts) => i32::try_from(ts.len()).map_or(Shape::Int(None), |n| Shape::Int(Some((n, n)))),
                Shape::Seq { min_len, max_len: Some(hi), .. } if hi <= MAX_I32_U32 => {
                    Shape::Int(Some((min_len.min(MAX_I32_U32) as i32, hi as i32)))
                }
                Shape::Seq { .. } => Shape::Int(Some((0, i32::MAX))),
                _ => Shape::Top,
            },
            (B::Append, [s, x]) => {
                let elem_x = self.infer_expr(x, in_prime, vars, env, steps);
                match self.infer_expr(s, in_prime, vars, env, steps) {
                    Shape::Tuple(mut ts) => {
                        std::sync::Arc::make_mut(&mut ts).push(elem_x);
                        Shape::Tuple(ts)
                    }
                    Shape::Seq { elem, min_len, max_len } => Shape::Seq {
                        elem: Box::new(join_shape(&elem, &elem_x)),
                        min_len: min_len.saturating_add(1),
                        max_len: max_len.and_then(|m| m.checked_add(1)).filter(|&v| v <= MAX_I32_U32),
                    },
                    _ => Shape::Top,
                }
            }
            (B::Concat, [a, b]) => {
                let sa = self.infer_expr(a, in_prime, vars, env, steps);
                let sb = self.infer_expr(b, in_prime, vars, env, steps);
                match (sa, sb) {
                    (Shape::Tuple(mut ta), Shape::Tuple(tb)) => {
                        std::sync::Arc::make_mut(&mut ta).extend(tb.iter().cloned());
                        Shape::Tuple(ta)
                    }
                    (a, b) => match (seq_elem_bounds(&a), seq_elem_bounds(&b)) {
                        (Some((ea, lo1, hi1)), Some((eb, lo2, hi2))) => Shape::Seq {
                            elem: Box::new(join_shape(&ea, &eb)),
                            min_len: lo1.saturating_add(lo2),
                            max_len: hi1.and_then(|x| hi2.and_then(|y| x.checked_add(y))).filter(|&v| v <= MAX_I32_U32),
                        },
                        _ => Shape::Top,
                    },
                }
            }
            (B::Head, [s]) => match self.infer_expr(s, in_prime, vars, env, steps) {
                Shape::Bottom => Shape::Bottom,
                Shape::Tuple(ts) if !ts.is_empty() => ts[0].clone(),
                Shape::Tuple(_) => Shape::Bottom,
                Shape::Seq { elem, .. } => *elem,
                _ => Shape::Top,
            },
            (B::Tail, [s]) => match self.infer_expr(s, in_prime, vars, env, steps) {
                Shape::Bottom => Shape::Bottom,
                Shape::Tuple(ts) if !ts.is_empty() => Shape::tuple(ts[1..].to_vec()),
                Shape::Tuple(_) => Shape::Bottom,
                Shape::Seq { elem, min_len, max_len } => {
                    Shape::Seq { elem, min_len: min_len.saturating_sub(1), max_len: max_len.map(|m| m.saturating_sub(1)) }
                }
                _ => Shape::Top,
            },
            (B::SubSeq | B::SelectSeq, [s, ..]) => match seq_elem_bounds(&self.infer_expr(s, in_prime, vars, env, steps)) {
                Some((elem, _, max_len)) => Shape::Seq { elem: Box::new(elem), min_len: 0, max_len },
                None => Shape::Top,
            },
            (B::ColonGt, [k, v]) => {
                let ks = self.infer_expr(k, in_prime, vars, env, steps);
                let vs = self.infer_expr(v, in_prime, vars, env, steps);
                if let ExprKind::Str(s) = &*k.kind {
                    if !self.all_keys.contains_str(s) {
                        return Shape::record(BTreeMap::from([(s.clone(), vs)]));
                    }
                }
                let exact_dom = match &*k.kind {
                    ExprKind::Num(_) => true,
                    ExprKind::Str(s) => !self.all_keys.contains_str(s),
                    _ => false,
                };
                Shape::Func { dom: Box::new(ks), exact_dom, range: Box::new(vs), max_dom: Some(1) }
            }
            (B::AtAt, [a, b]) => {
                let sa = self.infer_expr(a, in_prime, vars, env, steps);
                let sb = self.infer_expr(b, in_prime, vars, env, steps);
                if let (Shape::Record(ma), Shape::Record(mb)) = (&sa, &sb) {
                    if ma.len() + mb.len() <= 64 {
                        let mut merged = (**mb).clone();
                        for (k, v) in ma.iter() {
                            merged.insert(k.clone(), v.clone());
                        }
                        return Shape::record(merged);
                    }
                }
                match (fn_dom_range(&sa), fn_dom_range(&sb)) {
                    (Some((da, ra, ca)), Some((db, rb, cb))) => Shape::Func {
                        dom: Box::new(join_shape(&da, &db)),
                        exact_dom: false,
                        range: Box::new(join_shape(&ra, &rb)),
                        max_dom: ca.and_then(|x| cb.and_then(|y| x.checked_add(y))).filter(|&v| v <= MAX_I32_U32),
                    },
                    _ => Shape::Top,
                }
            }
            _ => Shape::Top,
        }
    }

    fn infer_fold_builtin(&self, op: B, args: &[Expr], in_prime: bool, vars: &[Shape], env: &CheckEnv, steps: &mut usize) -> Shape {
        match (op, args) {
            (B::FoldSet, [op_lam, base, set]) => {
                let Some(ac) = classify_ac_op(op_lam) else { return Shape::Top };
                let base_s = self.infer_expr(base, in_prime, vars, env, steps);
                let (elem_s, finite, max_card) = self.infer_set_info(set, in_prime, vars, env, steps);
                if !finite {
                    return Shape::Top;
                }
                self.infer_ac_fold_shape(ac, &base_s, &elem_s, max_card)
            }
            (B::FoldFunction, [op_lam, base, fun]) => {
                let Some(ac) = classify_ac_op(op_lam) else { return Shape::Top };
                let base_s = self.infer_expr(base, in_prime, vars, env, steps);
                let fun_s = self.infer_expr(fun, in_prime, vars, env, steps);
                let Some((dom, range, max_dom)) = fn_dom_range(&fun_s) else { return Shape::Top };
                let max_card = max_dom.or_else(|| shape_universe_size(&dom, self.groups));
                self.infer_ac_fold_shape(ac, &base_s, &range, max_card)
            }
            (B::FoldFunctionOnSet, [op_lam, base, fun, indices]) => {
                let Some(ac) = classify_ac_op(op_lam) else { return Shape::Top };
                let base_s = self.infer_expr(base, in_prime, vars, env, steps);
                let fun_s = self.infer_expr(fun, in_prime, vars, env, steps);
                let (_, finite, max_card) = self.infer_set_info(indices, in_prime, vars, env, steps);
                if !finite {
                    return Shape::Top;
                }
                let Some((_, range, _)) = fn_dom_range(&fun_s) else { return Shape::Top };
                self.infer_ac_fold_shape(ac, &base_s, &range, max_card)
            }
            (B::MapThenFoldSet, [op_lam, base, f_lam, choose_lam, set, ..]) if args.len() == 5 || args.len() == 6 => {
                let Some(ac) = classify_ac_op(op_lam) else { return Shape::Top };
                if !is_chooses_first_lambda(choose_lam) {
                    return Shape::Top;
                }
                let ExprKind::Lambda { params, body } = &*f_lam.kind else { return Shape::Top };
                let [p] = params.as_slice() else { return Shape::Top };
                let base_s = self.infer_expr(base, in_prime, vars, env, steps);
                let (elem_s, finite, max_card) = self.infer_set_info(set, in_prime, vars, env, steps);
                if !finite {
                    return Shape::Top;
                }
                let mut local_env = env.clone();
                local_env.bind_local(*p, elem_s, None);
                let mapped_s = self.infer_expr(body, in_prime, vars, &local_env, steps);
                self.infer_ac_fold_shape(ac, &base_s, &mapped_s, max_card)
            }
            (B::FoldSeq, [op_lam, base, seq]) => {
                let seq_s = self.infer_expr(seq, in_prime, vars, env, steps);
                if is_seq_shape(&seq_s) {
                    self.infer_seq_fold_shape(op_lam, base, seq, false, false, in_prime, vars, env, steps)
                } else {
                    let Some(ac) = classify_ac_op(op_lam) else { return Shape::Top };
                    let base_s = self.infer_expr(base, in_prime, vars, env, steps);
                    let Some((dom, range, max_dom)) = fn_dom_range(&seq_s) else { return Shape::Top };
                    let max_card = max_dom.or_else(|| shape_universe_size(&dom, self.groups));
                    self.infer_ac_fold_shape(ac, &base_s, &range, max_card)
                }
            }
            (B::FoldLeft, [op_lam, base, seq]) => self.infer_seq_fold_shape(op_lam, base, seq, false, true, in_prime, vars, env, steps),
            (B::FoldRight, [op_lam, seq, base]) => self.infer_seq_fold_shape(op_lam, base, seq, false, false, in_prime, vars, env, steps),
            (B::FoldLeftDomain, [op_lam, base, seq]) => {
                self.infer_seq_fold_shape(op_lam, base, seq, true, true, in_prime, vars, env, steps)
            }
            (B::FoldRightDomain, [op_lam, seq, base]) => {
                self.infer_seq_fold_shape(op_lam, base, seq, true, false, in_prime, vars, env, steps)
            }
            _ => Shape::Top,
        }
    }

    pub(in crate::optimize::phase::sym_totality) fn infer_ac_fold_shape(
        &self,
        ac: AcOpKind,
        base: &Shape,
        elem: &Shape,
        max_card: Option<u32>,
    ) -> Shape {
        if matches!(base, Shape::Bottom) {
            return Shape::Bottom;
        }
        if max_card == Some(0) || matches!(elem, Shape::Bottom) {
            return base.clone();
        }
        match ac {
            AcOpKind::IntAdd | AcOpKind::IntMul => match (base, elem, max_card) {
                (Shape::Int(Some(b_bounds)), Shape::Int(Some(e_bounds)), Some(c)) => {
                    Shape::Int(super::super::folds::ac_int_fold_bounds(ac, *b_bounds, *e_bounds, c))
                }
                (Shape::Int(_), Shape::Int(_), _) => Shape::Int(None),
                _ => Shape::Top,
            },
            AcOpKind::IntMax | AcOpKind::IntMin => match (base, elem) {
                (Shape::Int(Some(b_bounds)), Shape::Int(Some(e_bounds))) => {
                    Shape::Int(super::super::folds::ac_int_fold_bounds(ac, *b_bounds, *e_bounds, 1))
                }
                (Shape::Int(_), Shape::Int(_)) => Shape::Int(None),
                _ => Shape::Top,
            },
            AcOpKind::SetCup => match (base, elem) {
                (Shape::Set { elem: be, finite: bf, max_card: bc }, Shape::Set { elem: ee, finite: ef, max_card: ec }) => {
                    let joined = join_shape(be, ee);
                    let card = max_card
                        .and_then(|c| ec.and_then(|e| bc.and_then(|b| c.checked_mul(e)?.checked_add(b))))
                        .or_else(|| shape_universe_size(&joined, self.groups))
                        .filter(|&v| v <= MAX_I32_U32);
                    Shape::Set { elem: Box::new(joined), finite: *bf && *ef, max_card: card }
                }
                _ => Shape::Top,
            },
            AcOpKind::SetCap => match (base, elem) {
                (Shape::Set { elem: be, finite: bf, max_card: bc }, Shape::Set { finite: ef, .. }) => {
                    Shape::Set { elem: be.clone(), finite: *bf && *ef, max_card: *bc }
                }
                _ => Shape::Top,
            },
            AcOpKind::BoolAnd | AcOpKind::BoolOr => {
                if is_bool_shape(base) && is_bool_shape(elem) {
                    Shape::Bool
                } else {
                    Shape::Top
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::optimize::phase::sym_totality) fn infer_seq_fold_shape(
        &self,
        op_lam: &Expr,
        base: &Expr,
        seq: &Expr,
        on_domain: bool,
        acc_first: bool,
        in_prime: bool,
        vars: &[Shape],
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Shape {
        let ExprKind::Lambda { params, body } = &*op_lam.kind else { return Shape::Top };
        let [p0, p1] = params.as_slice() else { return Shape::Top };
        let seq_s = self.infer_expr(seq, in_prime, vars, env, steps);
        let Some((elem_s, _, max_len)) = seq_elem_bounds(&seq_s) else { return Shape::Top };
        let item_s = if on_domain {
            match max_len {
                Some(0) => Shape::Bottom,
                Some(hi) if hi <= MAX_I32_U32 => Shape::Int(Some((1, hi as i32))),
                _ => Shape::Int(None),
            }
        } else {
            elem_s
        };
        let mut acc = self.infer_expr(base, in_prime, vars, env, steps);
        if max_len == Some(0) {
            return acc;
        }
        let iters = max_len.map_or(16, |n| n.min(64));
        let (acc_param, item_param) = if acc_first { (*p0, *p1) } else { (*p1, *p0) };
        let mut converged = false;
        for _ in 0..iters {
            let mut local_env = env.clone();
            local_env.bind_local(acc_param, acc.clone(), None);
            local_env.bind_local(item_param, item_s.clone(), None);
            let next = self.infer_expr(body, in_prime, vars, &local_env, steps);
            let joined = cap_shape(join_shape(&acc, &next));
            if joined == acc {
                converged = true;
                break;
            }
            acc = joined;
        }
        if !converged && max_len.is_none_or(|n| n > 64) {
            acc = widen_shape(&acc);
            let mut local_env = env.clone();
            local_env.bind_local(acc_param, acc.clone(), None);
            local_env.bind_local(item_param, item_s, None);
            let next = self.infer_expr(body, in_prime, vars, &local_env, steps);
            if !shape_leq(&next, &acc) {
                return Shape::Top;
            }
        }
        acc
    }

    pub(in crate::optimize::phase::sym_totality) fn infer_set_info(
        &self,
        set: &Expr,
        in_prime: bool,
        vars: &[Shape],
        env: &CheckEnv,
        steps: &mut usize,
    ) -> (Shape, bool, Option<u32>) {
        match self.infer_expr(set, in_prime, vars, env, steps) {
            Shape::Set { elem, finite, max_card } => {
                let bound = if finite { max_card.or_else(|| shape_universe_size(&elem, self.groups)) } else { None };
                (*elem, finite, bound)
            }
            Shape::Bottom => (Shape::Bottom, true, Some(0)),
            _ => (Shape::Top, false, None),
        }
    }

    pub(in crate::optimize::phase::sym_totality) fn infer_set_elem(
        &self,
        set: &Expr,
        in_prime: bool,
        vars: &[Shape],
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Shape {
        self.infer_set_info(set, in_prime, vars, env, steps).0
    }

    pub(in crate::optimize::phase::sym_totality) fn set_elem_shape(
        &self,
        set: &Expr,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Shape {
        self.infer_set_elem(set, in_prime, &self.var_shapes, env, steps)
    }
}
