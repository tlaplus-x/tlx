//! Static shape hints and the choice of definitions worth materializing.

use std::collections::HashSet;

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
    let cfg = base.ip.cfg_values();
    let mut atoms: Vec<Value> = cfg.iter().flat_map(atoms_of).collect();
    let mut strs = HashSet::new();
    for f in base.ip.prog.files.iter().filter(|f| !f.path.starts_with("<stdlib>")) {
        for t in tlx_front::parse::token_texts(&f.src).1 {
            if strs.insert(t.clone()) {
                atoms.push(Value::str(&t));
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
}

/// The values each state variable is statically unioned with: for
/// `v' = v \cup S` (or a chain `v \cup A \cup B`) with a closed `S`, every
/// value of `S` is in `v`'s shape too. Joined into the observed shape before
/// the first layout (`Hints::seed`), a message set that starts empty infers
/// all of its record variants up front instead of missing the layout when a
/// deeper state first holds one.
fn union_seeds(base: &InterpModel) -> Vec<(usize, Shape)> {
    use tlx_sema::hir::ExprKind as H;
    let ip = &base.ip;
    // A constant definition that creates strings must not be evaluated
    // here: the strings it interns would precede the ones `Init` creates
    // (the same reason `reachable_const_values` skips them).
    let strings = StringMakers::typed(ip);
    let mut seeds: Vec<Option<Shape>> = vec![None; ip.prog.vars.len()];
    let mut stack: Vec<hir::Expr> = vec![base.init_expr().clone()];
    stack.extend(base.actions().iter().map(|a| a.expr.clone()));
    while let Some(e) = stack.pop() {
        if let H::Builtin { op: B::Cup, .. } = &*e.kind {
            let mut terms = Vec::new();
            flatten_union(&e, &mut terms);
            let vars: Vec<usize> = terms
                .iter()
                .filter_map(|t| match &*t.kind {
                    H::Var(v) => Some(v.idx()),
                    _ => None,
                })
                .collect();
            for var in vars {
                for t in &terms {
                    if matches!(&*t.kind, H::Var(_)) || !seed_term(base, &strings, t, 0) {
                        continue;
                    }
                    let Ok(v) = ip.eval(t, &tlx_eval::env::Env::default(), &tlx_eval::eval::Ctx::NONE) else { continue };
                    let Value::Set(es) = &v else { continue };
                    if es.len() > 64 || !es.iter().all(|e| concrete(e, 0)) {
                        continue;
                    }
                    let s = Shape::of(&v);
                    seeds[var] = Some(match seeds[var].take() {
                        Some(old) => old.join(&s),
                        None => s,
                    });
                }
            }
        }
        tlx_sema::visit::children(&e, &mut |c| stack.push(c.clone()));
    }
    seeds.into_iter().enumerate().filter_map(|(i, s)| s.map(|s| (i, s))).collect()
}

/// Whether `e` is a closed value the pre-run can evaluate without side
/// effects or materializing a lazy set: literals, pure constant definitions,
/// set/tuple/record literals and arithmetic over them.
fn seed_term(base: &InterpModel, strings: &StringMakers<'_>, e: &hir::Expr, depth: usize) -> bool {
    use tlx_sema::hir::{ExprKind as H, OpRef};
    let ip = &base.ip;
    if depth > 16 {
        return false;
    }
    fn all<'a>(base: &InterpModel, strings: &StringMakers<'_>, mut es: impl Iterator<Item = &'a hir::Expr>, depth: usize) -> bool {
        es.all(|x| seed_term(base, strings, x, depth + 1))
    }
    match &*e.kind {
        H::Num(_) | H::Str(_) | H::Bool(_) => true,
        H::Const(c) => match ip.const_op_ref(*c) {
            None => true,
            Some(OpRef::Def(d)) => seed_def(ip, strings, d),
            Some(_) => false,
        },
        H::Apply { op: OpRef::Def(d), args } => args.is_empty() && seed_def(ip, strings, *d),
        H::SetEnum(es) | H::Tuple(es) => all(base, strings, es.iter(), depth),
        H::Record(fs) => all(base, strings, fs.iter().map(|f| &f.1), depth),
        H::Apply { op: OpRef::Const(c), args } if args.is_empty() => match ip.const_op_ref(*c) {
            None => true,
            Some(OpRef::Def(d)) => seed_def(ip, strings, d),
            Some(_) => false,
        },
        H::Builtin { op, args } | H::Apply { op: OpRef::Builtin(op), args } => {
            !ip.is_effectful_builtin(*op)
                && matches!(op, B::Plus | B::Minus | B::Mul | B::Div | B::Mod | B::Neg | B::Pow | B::Gcd)
                && all(base, strings, args.iter(), depth)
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
/// it) at the given nesting depth.
fn concrete(v: &Value, depth: usize) -> bool {
    if depth > 6 {
        return false;
    }
    match v {
        Value::LazySet(_) | Value::LazyFcn(_) | Value::Interval(..) => false,
        Value::Set(es) | Value::Tuple(es) => es.iter().all(|x| concrete(x, depth + 1)),
        Value::Record(fs) => fs.iter().all(|(_, x)| concrete(x, depth + 1)),
        Value::Fcn(ps, _) => ps.iter().all(|(k, x)| concrete(k, depth + 1) && concrete(x, depth + 1)),
        _ => true,
    }
}

/// The operands of a `\cup` chain.
fn flatten_union<'a>(e: &'a hir::Expr, out: &mut Vec<&'a hir::Expr>) {
    use tlx_sema::hir::ExprKind as H;
    if let H::Builtin { op: B::Cup, args } = &*e.kind {
        for a in args {
            flatten_union(a, out);
        }
    } else {
        out.push(e);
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
    stack.extend(base.actions().iter().map(|a| a.expr.clone()));
    for es in [base.invariant_exprs(), base.constraint_exprs(), base.action_constraint_exprs(), base.action_property_exprs()] {
        stack.extend(es.iter().cloned());
    }
    stack.extend(base.view_expr().cloned());
    let mut seen = HashSet::new();
    let mut consts = Vec::new();
    while let Some(e) = stack.pop() {
        let mut def = |d: DefId, stack: &mut Vec<hir::Expr>| {
            let d = ip.redirect_def(d);
            if !seen.insert(d) {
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
            ip.eval(&call, &tlx_eval::env::Env::default(), &tlx_eval::eval::Ctx::NONE).ok()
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
            let d = ip.redirect_def(*d);
            let zero = matches!(&*e.kind, H::Apply { args, .. } if args.is_empty());
            if seen.insert(d) {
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
        let projected = base.ordered_projection().is_none() && !base.has_projected_symmetry() && base.tuple_view_vars().is_some();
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
