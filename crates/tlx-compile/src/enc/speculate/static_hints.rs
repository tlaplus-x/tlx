//! Static shape hints and the choice of definitions worth materializing.

use std::collections::HashSet;
use std::sync::Arc;

use tlx_eval::env::{Binding, Env};
use tlx_eval::strings::StringMakers;
use tlx_eval::InterpModel;
use tlx_layout::infer::Hints;
use tlx_layout::Shape;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefId};
use tlx_value::Value;

use super::model_strings;

/// Static hints for shape inference: atoms (cfg model values, string
/// literals), integer ranges (cfg integers, constant intervals/sets) and the
/// closed values state variables are unioned with (`union_seeds`).
pub fn hints(base: &InterpModel) -> Hints {
    base.ip.with_eval_fuel(tlx_eval::Interp::PROBE_PASS_FUEL, || {
        let cfg = base.ip.cfg_values();
        let mut atoms: Vec<Value> = cfg.iter().flat_map(atoms_of).collect();
        let mut strs = HashSet::new();
        for f in base.ip.prog.files.iter().filter(|f| !f.path.starts_with("<stdlib>")) {
            for t in &f.token_texts().1 {
                if strs.insert(t.clone()) {
                    atoms.push(Value::str(t));
                }
            }
        }
        let mut int_ranges: Vec<(i64, i64)> =
            cfg.iter().filter_map(|v| if let Value::Int(i) = v { Some((0.min(*i), 0.max(*i))) } else { None }).collect();
        for v in reachable_const_values(base).iter().chain(cfg.iter()) {
            match v {
                Value::Interval(lo, hi) if lo <= hi && hi - lo < 1 << 20 => int_ranges.push((*lo, *hi)),
                Value::Set(es) if !es.is_empty() && es.iter().all(|e| matches!(e, Value::Int(_))) => {
                    let ints = es.iter().filter_map(|e| if let Value::Int(i) = e { Some(*i) } else { None });
                    int_ranges.push(ints.fold((i64::MAX, i64::MIN), |(a, b), i| (a.min(i), b.max(i))));
                }
                _ => {}
            }
        }
        Hints { atoms, int_ranges, seed: union_seeds(base) }
    })
}

/// The values each state variable is statically assigned or unioned with:
/// for `v' = v \cup S` (or `v' = S` / `v = S` in `Init`, through conjunctions,
/// disjunctions, `IF`/`CASE` branches, existential binders, and non-recursive
/// user `DefKind::Op` helpers with closed arguments), every closed concrete
/// set `S` is joined into `v`'s shape before the first layout (`Hints::seed`).
/// Pure guards (e.g. `x \in v \cup ExtraSet`) are never visited.
fn union_seeds(base: &InterpModel) -> Vec<(usize, Shape)> {
    const MAX_STEPS_PER_ROOT: usize = 1024;
    let ip = &base.ip;
    // A constant definition that creates strings must not be evaluated
    // here: the strings it interns would precede the ones `Init` creates
    // (the same reason `reachable_const_values` skips them).
    let strings = StringMakers::typed(ip);
    let mut seeds: Vec<Option<Shape>> = vec![None; ip.prog.vars.len()];
    let mut active = Vec::new();
    let empty = Env::default();
    let mut budget = MAX_STEPS_PER_ROOT;
    collect_assign_seeds(base, &strings, base.init_expr(), &empty, false, &mut active, 0, &mut budget, &mut seeds);
    for a in base.actions() {
        let mut budget = MAX_STEPS_PER_ROOT;
        collect_assign_seeds(base, &strings, &a.expr, &a.env, true, &mut active, 0, &mut budget, &mut seeds);
    }
    seeds.into_iter().enumerate().filter_map(|(i, s)| s.map(|s| (i, s))).collect()
}

/// Bind each parameter of `def` whose argument is a closed concrete `seed_term`.
fn bind_closed_args(base: &InterpModel, strings: &StringMakers<'_>, params: &[hir::LocalId], args: &[hir::Expr], env: &Env) -> Env {
    let ip = &base.ip;
    let mut bindings = Vec::new();
    for (&param, arg) in params.iter().zip(args) {
        if seed_term(base, strings, arg, env, 0) {
            if let Ok(v) = ip.eval_pure_bounded(arg, env, tlx_eval::Interp::CONST_FOLD_EVAL_FUEL) {
                if concrete(&v, 0) {
                    bindings.push((param, Binding::Val(v)));
                }
            }
        }
    }
    if bindings.is_empty() {
        env.clone()
    } else {
        env.bind_all(bindings)
    }
}

/// Resolve a non-recursive, non-constant user `DefKind::Op` call target.
fn resolve_user_op<'a>(
    ip: &'a tlx_eval::Interp,
    op: &hir::OpRef,
    args: &[hir::Expr],
    active: &[DefId],
) -> Option<(DefId, &'a hir::Def, &'a hir::Expr)> {
    use tlx_sema::hir::{DefKind, OpRef};
    let d = match op {
        OpRef::Def(d) => Some(*d),
        OpRef::Const(c) => match ip.const_op_ref(*c) {
            Some(OpRef::Def(d)) => Some(d),
            _ => None,
        },
        _ => None,
    }?;
    let d = ip.redirect_def(d);
    if active.contains(&d) || ip.is_const_def(d) || ip.has_def_value(d) {
        return None;
    }
    let def = &ip.prog.defs[d.idx()];
    if def.builtin.is_some() || def.params.len() != args.len() {
        return None;
    }
    let DefKind::Op(body) = &def.kind else { return None };
    Some((d, def, body))
}

/// Environments for walking an existential binder `\E x \in S : body`: if `S`
/// is a small closed concrete set, bind `x` to its elements (capped at 16
/// combinations, falling back to the first element when larger); an empty `S`
/// yields no environments; otherwise leave `x` unbound so constant terms in
/// `body` can still be seeded.
fn exists_envs(base: &InterpModel, strings: &StringMakers<'_>, bounds: &[hir::Bound], env: &Env) -> Vec<Env> {
    let mut envs = vec![env.clone()];
    for b in bounds {
        let hir::BoundVars::Many(vars) = &b.vars else { continue };
        let mut next = Vec::new();
        for cur in envs {
            if !seed_term(base, strings, &b.set, &cur, 0) {
                next.push(cur);
                continue;
            }
            let Ok(Value::Set(es)) = base.ip.eval_pure_bounded(&b.set, &cur, tlx_eval::Interp::CONST_FOLD_EVAL_FUEL) else {
                next.push(cur);
                continue;
            };
            if es.is_empty() {
                continue;
            }
            if es.len() > 64 || !es.iter().all(|e| concrete(e, 0)) {
                next.push(cur);
                continue;
            }
            if vars.len() == 1 && next.len().saturating_add(es.len()) <= 16 {
                for v in es.iter() {
                    next.push(cur.bind(vars[0], Binding::Val(v.clone())));
                }
            } else {
                let sample = es[0].clone();
                next.push(cur.bind_all(vars.iter().map(|&id| (id, Binding::Val(sample.clone())))));
            }
        }
        envs = next;
        if envs.is_empty() {
            break;
        }
    }
    envs
}

/// Walk assignment positions in `Init` (`primed == false`) or an action
/// (`primed == true`), collecting closed set seeds for `v = rhs` / `v' = rhs`.
#[allow(clippy::too_many_arguments)]
fn collect_assign_seeds(
    base: &InterpModel,
    strings: &StringMakers<'_>,
    e: &hir::Expr,
    env: &Env,
    primed: bool,
    active: &mut Vec<DefId>,
    depth: usize,
    budget: &mut usize,
    seeds: &mut [Option<Shape>],
) {
    use tlx_sema::hir::ExprKind as H;
    if depth > 16 || *budget == 0 {
        return;
    }
    *budget -= 1;
    let ip = &base.ip;
    match &*e.kind {
        H::And(es) | H::Or(es) => {
            for c in es {
                collect_assign_seeds(base, strings, c, env, primed, active, depth + 1, budget, seeds);
            }
        }
        H::If { then, els, .. } => {
            collect_assign_seeds(base, strings, then, env, primed, active, depth + 1, budget, seeds);
            collect_assign_seeds(base, strings, els, env, primed, active, depth + 1, budget, seeds);
        }
        H::Case { arms, other } => {
            for (_, body) in arms {
                collect_assign_seeds(base, strings, body, env, primed, active, depth + 1, budget, seeds);
            }
            if let Some(body) = other {
                collect_assign_seeds(base, strings, body, env, primed, active, depth + 1, budget, seeds);
            }
        }
        H::Let { body, .. } => collect_assign_seeds(base, strings, body, env, primed, active, depth + 1, budget, seeds),
        H::Quant { kind: hir::QuantKind::Exists, bounds, body } => {
            for e2 in exists_envs(base, strings, bounds, env) {
                collect_assign_seeds(base, strings, body, &e2, primed, active, depth + 1, budget, seeds);
            }
        }
        H::BoxAction { action, .. } | H::AngleAction { action, .. } if primed => {
            collect_assign_seeds(base, strings, action, env, primed, active, depth + 1, budget, seeds);
        }
        H::Builtin { op: B::Implies, args } if args.len() == 2 => {
            collect_assign_seeds(base, strings, &args[1], env, primed, active, depth + 1, budget, seeds);
        }
        H::Apply { op, args } => {
            let Some((d, def, body)) = resolve_user_op(ip, op, args, active) else { return };
            let call_env = bind_closed_args(base, strings, &def.params, args, env);
            active.push(d);
            collect_assign_seeds(base, strings, body, &call_env, primed, active, depth + 1, budget, seeds);
            active.pop();
        }
        H::Builtin { op: B::Eq, args } if args.len() == 2 => {
            let var = match (primed, &*args[0].kind) {
                (true, H::Builtin { op: B::Prime, args: p }) if p.len() == 1 => match &*p[0].kind {
                    H::Var(v) => Some(v.idx()),
                    _ => None,
                },
                (false, H::Var(v)) => Some(v.idx()),
                _ => None,
            };
            if let Some(var) = var {
                collect_rhs_seeds(base, strings, &args[1], var, env, active, 0, budget, seeds);
            }
        }
        _ => {}
    }
}

/// Extract closed concrete set seeds from the right-hand side of an assignment
/// to `var` (`v' = rhs` or `v = rhs`), walking `\cup` chains, `IF`/`CASE`/`LET`
/// branches, and non-recursive user helper definitions.
#[allow(clippy::too_many_arguments)]
fn collect_rhs_seeds(
    base: &InterpModel,
    strings: &StringMakers<'_>,
    rhs: &hir::Expr,
    var: usize,
    env: &Env,
    active: &mut Vec<DefId>,
    depth: usize,
    budget: &mut usize,
    seeds: &mut [Option<Shape>],
) {
    use tlx_sema::hir::ExprKind as H;
    if depth > 16 || *budget == 0 {
        return;
    }
    *budget -= 1;
    let ip = &base.ip;
    match &*rhs.kind {
        H::Builtin { op: B::Cup, args } => {
            for a in args {
                collect_rhs_seeds(base, strings, a, var, env, active, depth + 1, budget, seeds);
            }
        }
        H::If { then, els, .. } => {
            collect_rhs_seeds(base, strings, then, var, env, active, depth + 1, budget, seeds);
            collect_rhs_seeds(base, strings, els, var, env, active, depth + 1, budget, seeds);
        }
        H::Case { arms, other } => {
            for (_, body) in arms {
                collect_rhs_seeds(base, strings, body, var, env, active, depth + 1, budget, seeds);
            }
            if let Some(body) = other {
                collect_rhs_seeds(base, strings, body, var, env, active, depth + 1, budget, seeds);
            }
        }
        H::Let { body, .. } => collect_rhs_seeds(base, strings, body, var, env, active, depth + 1, budget, seeds),
        _ => {
            if seed_term(base, strings, rhs, env, 0) {
                let Ok(v) = ip.eval_pure_bounded(rhs, env, tlx_eval::Interp::CONST_FOLD_EVAL_FUEL) else { return };
                let Value::Set(es) = &v else { return };
                if es.is_empty() || es.len() > 64 || !es.iter().all(|e| concrete(e, 0)) {
                    return;
                }
                let s = Shape::of(&v);
                seeds[var] = Some(match seeds[var].take() {
                    Some(old) => old.join(&s),
                    None => s,
                });
                return;
            }
            if let H::Apply { op, args } = &*rhs.kind {
                if let Some((d, def, body)) = resolve_user_op(ip, op, args, active) {
                    let call_env = bind_closed_args(base, strings, &def.params, args, env);
                    active.push(d);
                    collect_rhs_seeds(base, strings, body, var, &call_env, active, depth + 1, budget, seeds);
                    active.pop();
                }
            }
        }
    }
}

/// Whether `e` is a closed value the pre-run can evaluate without side
/// effects or materializing a lazy set: literals, closed local bindings, pure
/// constant definitions, set/tuple/record literals and arithmetic over them.
fn seed_term(base: &InterpModel, strings: &StringMakers<'_>, e: &hir::Expr, env: &Env, depth: usize) -> bool {
    use tlx_sema::hir::{DefKind, ExprKind as H, OpRef};
    let ip = &base.ip;
    if depth > 16 {
        return false;
    }
    fn all<'a>(
        base: &InterpModel,
        strings: &StringMakers<'_>,
        mut es: impl Iterator<Item = &'a hir::Expr>,
        env: &Env,
        depth: usize,
    ) -> bool {
        es.all(|x| seed_term(base, strings, x, env, depth + 1))
    }
    match &*e.kind {
        H::Num(_) | H::Str(_) | H::Bool(_) => true,
        H::Local(l) => matches!(env.lookup(*l), Some(Binding::Val(_))),
        H::Const(c) => match ip.const_op_ref(*c) {
            None => true,
            Some(OpRef::Def(d)) => seed_def(ip, strings, d),
            Some(_) => false,
        },
        H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
            let d = ip.redirect_def(*d);
            if ip.is_const_def(d) {
                seed_def(ip, strings, d)
            } else {
                let def = &ip.prog.defs[d.idx()];
                def.builtin.is_none()
                    && def.params.is_empty()
                    && !ip.has_def_value(d)
                    && matches!(&def.kind, DefKind::Op(body) if seed_term(base, strings, body, env, depth + 1))
            }
        }
        H::SetEnum(es) | H::Tuple(es) => all(base, strings, es.iter(), env, depth),
        H::Record(fs) => all(base, strings, fs.iter().map(|f| &f.1), env, depth),
        H::Apply { op: OpRef::Const(c), args } if args.is_empty() => match ip.const_op_ref(*c) {
            None => true,
            Some(OpRef::Def(d)) => seed_def(ip, strings, d),
            Some(_) => false,
        },
        H::Builtin { op, args } | H::Apply { op: OpRef::Builtin(op), args } => {
            !ip.is_effectful_builtin(*op)
                && matches!(op, B::Plus | B::Minus | B::Mul | B::Div | B::Mod | B::Neg | B::Pow | B::Gcd)
                && all(base, strings, args.iter(), env, depth)
        }
        _ => false,
    }
}

/// Whether the constant definition `d` is a pure value that creates no
/// strings: evaluating it while computing the hints would intern them
/// before `Init` does.
fn seed_def(ip: &tlx_eval::Interp, strings: &StringMakers<'_>, d: hir::DefId) -> bool {
    let d = ip.redirect_def(d);
    ip.is_const_def(d) && ip.is_pure_def(d) && !strings.applied(d)
}

/// Whether `v` holds no lazy set or function (`Shape::of` would materialize
/// it) and stays bounded at the given nesting depth.
fn concrete(v: &Value, depth: usize) -> bool {
    if depth > 6 {
        return false;
    }
    match v {
        Value::LazySet(_) | Value::LazyFcn(_) | Value::Interval(..) => false,
        Value::Set(es) | Value::Tuple(es) => es.len() <= 64 && es.iter().all(|x| concrete(x, depth + 1)),
        Value::Record(fs) => fs.iter().all(|(_, x)| concrete(x, depth + 1)),
        Value::Fcn(ps, _) => ps.len() <= 64 && ps.iter().all(|(k, x)| concrete(k, depth + 1) && concrete(x, depth + 1)),
        _ => true,
    }
}

/// Values of the 0-ary constant definitions the model uses (from Init, the
/// actions, invariants, constraints, action properties and VIEW), and of
/// the nondeterministic ones: other unused ones may be expensive (e.g. a CHOOSE over all graphs that the cfg
/// replaces by another definition).
fn reachable_const_values(base: &InterpModel) -> Vec<Value> {
    use tlx_sema::hir::{DefKind, ExprKind as H, OpRef};
    let ip = &base.ip;
    let mut stack: Vec<hir::Expr> = vec![base.init_expr().clone()];
    let mut seen_action_exprs = HashSet::new();
    for a in base.actions() {
        if seen_action_exprs.insert(Arc::as_ptr(&a.expr.kind) as usize) {
            stack.push(a.expr.clone());
        }
    }
    for es in [base.invariant_exprs(), base.constraint_exprs(), base.action_constraint_exprs(), base.action_property_exprs()] {
        stack.extend(es.iter().cloned());
    }
    stack.extend(base.view_expr().cloned());
    let mut seen = HashSet::new();
    let mut consts = Vec::new();
    while let Some(e) = stack.pop() {
        let mut def = |d: DefId, stack: &mut Vec<hir::Expr>| {
            if ip.has_def_value(d) {
                return;
            }
            let d = ip.redirect_def(d);
            if !seen.insert(d) || ip.has_def_value(d) {
                return;
            }
            let def = &ip.prog.defs[d.idx()];
            if def.builtin.is_some() {
                return;
            }
            if ip.is_const_def(d) {
                consts.push(d);
            }
            match &def.kind {
                DefKind::Op(b) => stack.push(b.clone()),
                DefKind::Fn { body, bounds } => {
                    stack.push(body.clone());
                    stack.extend(bounds.iter().map(|b| b.set.clone()));
                }
                DefKind::Pending => {}
            }
        };
        match &*e.kind {
            H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) => def(*d, &mut stack),
            H::Apply { op: OpRef::Const(c), .. } | H::OpArg(OpRef::Const(c)) => {
                if let Some(OpRef::Def(d)) = ip.const_op_ref(*c) {
                    def(d, &mut stack);
                }
            }
            _ => {}
        }
        tlx_sema::visit::children(&e, &mut |c| stack.push(c.clone()));
    }
    // Constants making random choices (or printing) are evaluated even if
    // unused, all in definition order, as TLC does at startup (the first
    // evaluation of a random constant draws from the seeded generator).
    consts.extend(
        (0..ip.prog.defs.len() as u32)
            .map(DefId)
            .filter(|d| ip.is_const_def(*d) && !ip.is_pure_def(*d) && ip.prog.defs[d.idx()].builtin.is_none()),
    );
    consts.sort();
    consts.dedup();
    // (Not a definition TLC evaluates at first use that would create strings
    // now: see `search_makes_strings`.)
    let strings = StringMakers::typed(ip);
    consts
        .into_iter()
        .filter(|d| !strings.applied(*d))
        .filter_map(|d| {
            let call = hir::Expr::new(H::Apply { op: OpRef::Def(d), args: Vec::new() }, ip.prog.defs[d.idx()].span);
            ip.eval_pure_bounded(&call, &tlx_eval::env::Env::default(), tlx_eval::Interp::CONST_FOLD_EVAL_FUEL).ok()
        })
        .collect()
}

/// The atoms (model values, strings) occurring in a value.
fn atoms_of(v: &Value) -> Vec<Value> {
    match v {
        Value::ModelValue(_) | Value::Str(_) => vec![v.clone()],
        Value::Set(es) | Value::Tuple(es) => es.iter().flat_map(atoms_of).collect(),
        Value::Record(fs) => fs.iter().flat_map(|(_, x)| atoms_of(x)).collect(),
        Value::Fcn(ps, _) => ps.iter().flat_map(|(k, x)| atoms_of(k).into_iter().chain(atoms_of(x))).collect(),
        _ => Vec::new(),
    }
}

/// 0-ary state-level definitions used by invariants and action properties
/// (directly or through other definitions): candidates for materialization.
pub fn materialize_candidates(base: &InterpModel) -> Vec<DefId> {
    use tlx_sema::hir::{DefKind, ExprKind as H, OpRef};
    let ip = &base.ip;
    // Probing a definition in every pre-run state would create its strings
    // ahead of the search (see `search_makes_strings`). (`Tail`, `SubSeq`
    // and `\o` of the sequences of the states create none.)
    let strings = model_strings(base);
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut stack: Vec<hir::Expr> = base.invariant_exprs().iter().chain(base.action_property_exprs()).cloned().collect();
    while let Some(e) = stack.pop() {
        if let H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) = &*e.kind {
            if ip.has_def_value(*d) {
                continue;
            }
            let d = ip.redirect_def(*d);
            let zero = matches!(&*e.kind, H::Apply { args, .. } if args.is_empty());
            if seen.insert(d) && !ip.has_def_value(d) {
                if zero && ip.is_state_cacheable(d) && !strings.applied(d) {
                    out.push(d);
                }
                match &ip.prog.defs[d.idx()].kind {
                    DefKind::Op(b) => stack.push(b.clone()),
                    DefKind::Fn { body, bounds } => {
                        stack.push(body.clone());
                        stack.extend(bounds.iter().map(|b| b.set.clone()));
                    }
                    DefKind::Pending => {}
                }
            }
        }
        tlx_sema::visit::children(&e, &mut |c| stack.push(c.clone()));
    }
    // The VIEW definition: its shape lets fingerprints be computed natively
    // (see `EncModel`).
    // It is evaluated in states only, so a definition classified
    // action-level only because its operators take operator arguments (by
    // name) qualifies too, if nothing it applies reads the next state.
    if let Some(d) = view_def(base) {
        let projected = base.ordered_projection().is_none() && base.tuple_view_vars().is_some();
        if !projected && !seen.contains(&d) && (ip.is_state_cacheable(d) || state_level_def(base, d)) {
            out.push(d);
        }
    }
    out.sort();
    out
}

/// Whether 0-ary definition `d` is a deterministic function of the current
/// state: not constant-level, and neither it nor anything it applies
/// (definitions, LET definitions) primes, uses UNCHANGED, ENABLED or a
/// temporal operator, or a nondeterministic or side-effecting builtin.
fn state_level_def(base: &InterpModel, d: DefId) -> bool {
    use tlx_sema::builtins::Builtin as B;
    use tlx_sema::hir::{DefKind, ExprKind as H, OpRef};
    let ip = &base.ip;
    let def = &ip.prog.defs[d.idx()];
    if !def.params.is_empty() || def.builtin.is_some() || ip.is_const_def(d) || ip.has_def_value(d) || !matches!(def.kind, DefKind::Op(_)) {
        return false;
    }
    let mut seen = HashSet::new();
    let mut stack = vec![d];
    while let Some(x) = stack.pop() {
        if !seen.insert(x) {
            continue;
        }
        let exprs: Vec<&hir::Expr> = match &ip.prog.defs[x.idx()].kind {
            DefKind::Op(b) => vec![b],
            DefKind::Fn { body, bounds } => std::iter::once(body).chain(bounds.iter().map(|b| &b.set)).collect(),
            DefKind::Pending => return false,
        };
        let mut ok = true;
        let mut todo: Vec<hir::Expr> = exprs.into_iter().cloned().collect();
        while let Some(e) = todo.pop() {
            match &*e.kind {
                H::Builtin { op, .. }
                    if ip.is_effectful_builtin(*op)
                        || matches!(op, B::Prime | B::Unchanged | B::Enabled | B::Always | B::Eventually | B::LeadsTo) =>
                {
                    ok = false
                }
                H::BoxAction { .. } | H::AngleAction { .. } | H::Fairness { .. } => ok = false,
                H::Apply { op: OpRef::Def(y), .. } | H::OpArg(OpRef::Def(y)) => stack.push(ip.redirect_def(*y)),
                H::Apply { op: OpRef::Const(_), .. } => ok = false,
                H::Let { defs, .. } => stack.extend(defs.iter().copied()),
                _ => {}
            }
            tlx_sema::visit::children(&e, &mut |c| todo.push(c.clone()));
        }
        if !ok {
            return false;
        }
    }
    true
}

/// The components of the VIEW definition `d` if its body is a tuple literal.
pub(in crate::enc) fn view_tuple(base: &InterpModel, d: DefId) -> Option<&[hir::Expr]> {
    match &base.ip.prog.defs[d.idx()].kind {
        hir::DefKind::Op(body) => match &*body.kind {
            hir::ExprKind::Tuple(es) => Some(es),
            _ => None,
        },
        _ => None,
    }
}

/// The 0-ary definition named by the cfg's VIEW, if any.
pub(in crate::enc) fn view_def(base: &InterpModel) -> Option<DefId> {
    use tlx_sema::hir::{ExprKind as H, OpRef};
    match &*base.view_expr()?.kind {
        H::Apply { op: OpRef::Def(d), args } if args.is_empty() => Some(base.ip.redirect_def(*d)),
        _ => None,
    }
}
