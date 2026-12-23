//! Structural helpers, `Enumerator::target` preservation wrappers, and public
//! forward-domain queries backed by [`SymNormalizer`].

use std::collections::{BTreeSet, HashMap, HashSet};

use tlx_front::cfg::Config;

use crate::{
    builtins::{Builtin as B, Effect},
    hir::*,
    visit, Program,
};

use super::super::{domain::Atom, ConstSubstTarget};

fn is_syntactic_target_or_frame(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Var(_) => true,
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => is_syntactic_target_or_frame(&args[0]),
        ExprKind::Tuple(es) => !es.is_empty() && es.iter().all(is_syntactic_target_or_frame),
        _ => false,
    }
}

/// Prevent non-nullary operator calls (e.g. `Id(owner')`), operator parameters/lambdas,
/// constant substitutions, and `InstVar`s from normalizing into bare assignment targets or
/// `UNCHANGED` variable frames that `Enumerator::target` / `Enumerator::unchanged` reject.
pub(in crate::optimize::phase) fn block_non_target(e: Expr) -> Expr {
    if is_syntactic_target_or_frame(&e) {
        let span = e.span;
        Expr::new(ExprKind::Builtin { op: B::TLCEval, args: vec![e] }, span)
    } else {
        e
    }
}

/// `Enumerator::var_of` looks through `LET` for a single variable (`LET a == 1 IN x`),
/// whereas `Enumerator::unchanged` treats `UNCHANGED (LET a == 1 IN <<x, y>>)` as a test.
pub(in crate::optimize::phase) fn block_unchanged_tuple(e: Expr) -> Expr {
    if matches!(&*e.kind, ExprKind::Tuple(es) if !es.is_empty() && es.iter().all(is_syntactic_target_or_frame)) {
        let span = e.span;
        Expr::new(ExprKind::Builtin { op: B::TLCEval, args: vec![e] }, span)
    } else {
        e
    }
}

pub(super) fn expr_contains_at(e: &Expr) -> bool {
    if matches!(&*e.kind, ExprKind::At) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |c| found |= expr_contains_at(c));
    found
}

/// Look up an already-resolved root definition or constant by name without
/// mutating `Program`. Fails closed if absent or still `Pending`.
pub(in crate::optimize::phase) fn lookup_resolved_root(program: &Program, name: &str) -> Option<RootSymbol> {
    program.lookup_resolved_root(name)
}

/// Returns `Some(n)` only when every element of `set` is provably a tuple of
/// exact length `n`. Never guesses on variables or heterogeneous sets.
pub(in crate::optimize::phase) fn exact_tuple_arity(set: &Expr) -> Option<usize> {
    match &*set.kind {
        ExprKind::Builtin { op: B::Times, args } if !args.is_empty() => Some(args.len()),
        ExprKind::SetEnum(es) if !es.is_empty() => {
            let mut arity = None;
            for e in es {
                let ExprKind::Tuple(ts) = &*e.kind else { return None };
                match arity {
                    None => arity = Some(ts.len()),
                    Some(n) if n != ts.len() => return None,
                    _ => {}
                }
            }
            arity
        }
        ExprKind::SetMap { expr, .. } => match &*expr.kind {
            ExprKind::Tuple(ts) => Some(ts.len()),
            _ => None,
        },
        ExprKind::SetFilter { bound, .. } => exact_tuple_arity(&bound.set),
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => exact_tuple_arity(&args[0]),
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
            let a = exact_tuple_arity(&args[0])?;
            let b = exact_tuple_arity(&args[1])?;
            (a == b).then_some(a)
        }
        _ => None,
    }
}

pub(super) fn is_infallible_path(path: &[ExceptKey]) -> bool {
    path.iter().all(|k| match k {
        ExceptKey::Field(_) => true,
        ExceptKey::Index(args) => args.iter().all(|a| {
            matches!(
                &*a.kind,
                ExprKind::Local(_) | ExprKind::Var(_) | ExprKind::Const(_) | ExprKind::Num(_) | ExprKind::Str(_) | ExprKind::Bool(_)
            )
        }),
    })
}

pub(super) fn paths_disjoint(a: &[ExceptKey], b: &[ExceptKey]) -> bool {
    a.iter().zip(b).any(|(a, b)| match (a, b) {
        (ExceptKey::Field(a), ExceptKey::Field(b)) => a != b,
        (ExceptKey::Index(ax), ExceptKey::Index(bx)) if ax.len() == 1 && bx.len() == 1 => {
            match (Atom::literal(&ax[0]), Atom::literal(&bx[0])) {
                (Some(la), Some(lb)) => la != lb,
                _ => false,
            }
        }
        _ => false,
    })
}

const MAX_DESUGAR_AT_NODES: usize = 100_000;

/// Desugar `ExprKind::At` inside `ExprKind::Except` using exact lexical `@`
/// scoping (outer `@` for `base` and update `path` indices, inner `@` for each
/// update RHS). Fails closed (`None`) whenever a later update uses `@` after an
/// earlier update that is not provably disjoint (`paths_disjoint`), or when a
/// bare `@` appears outside an `Except` RHS, or on budget exhaustion.
pub(in crate::optimize::phase) fn desugar_except_at(e: &Expr) -> Option<Expr> {
    let mut unused = false;
    let mut budget = MAX_DESUGAR_AT_NODES;
    desugar_except_at_rec(e, None, &mut unused, &mut budget)
}

fn desugar_except_at_rec(e: &Expr, outer_at: Option<&Expr>, used_outer_at: &mut bool, budget: &mut usize) -> Option<Expr> {
    *budget = budget.checked_sub(1)?;
    match &*e.kind {
        ExprKind::At => {
            let repl = outer_at?;
            *used_outer_at = true;
            Some(repl.clone())
        }
        ExprKind::Except { base, updates } => {
            let base_d = desugar_except_at_rec(base, outer_at, used_outer_at, budget)?;
            let mut expanded: Vec<(Vec<ExceptKey>, Expr)> = Vec::with_capacity(updates.len());
            for (path, rhs) in updates {
                let mut keys = Vec::with_capacity(path.len());
                let mut old = base_d.clone();
                for key in path {
                    let key_d = match key {
                        ExceptKey::Field(f) => ExceptKey::Field(f.clone()),
                        ExceptKey::Index(args) => {
                            let args_d = args
                                .iter()
                                .map(|a| desugar_except_at_rec(a, outer_at, used_outer_at, budget))
                                .collect::<Option<Vec<_>>>()?;
                            ExceptKey::Index(args_d)
                        }
                    };
                    old = Expr::new(
                        match &key_d {
                            ExceptKey::Field(f) => ExprKind::Field { record: old, field: f.clone() },
                            ExceptKey::Index(args) => ExprKind::FnApp { func: old, args: args.clone() },
                        },
                        rhs.span,
                    );
                    keys.push(key_d);
                }
                let mut inner_used = false;
                let rhs_d = desugar_except_at_rec(rhs, Some(&old), &mut inner_used, budget)?;
                // TLA+ EXCEPT updates are sequential: reading from `base_d` is
                // sound only when no prior update can alias `keys`.
                if inner_used && expanded.iter().any(|(prior, _)| !paths_disjoint(prior, &keys)) {
                    return None;
                }
                expanded.push((keys, rhs_d));
            }
            Some(Expr::new(ExprKind::Except { base: base_d, updates: expanded }, e.span))
        }
        _ => {
            let mut out = e.clone();
            let mut ok = true;
            visit::children_mut(&mut out, &mut |child| {
                if ok {
                    if let Some(c) = desugar_except_at_rec(child, outer_at, used_outer_at, budget) {
                        *child = c;
                    } else {
                        ok = false;
                    }
                }
            });
            ok.then_some(out)
        }
    }
}

/// Transitively prove that `root` is pure, state-level, and lexically closed
/// (references no `LocalId` or `@` bound outside `root` itself, including
/// through transitively called definitions and `.cfg` constant substitutions),
/// returning the exact set of state `VarId`s it may read.
///
/// Returns `None` if any reachable expression captures an enclosing local or
/// `@`, uses `Prime`/`Unchanged`/`Enabled`/temporal/unbounded/higher-order/
/// `InstVar`/`Pending`/non-pure constructs, or exceeds the traversal budget.
pub(in crate::optimize::phase) fn opaque_recursive_def_vars(
    program: &Program,
    cfg: &Config,
    root: DefId,
    cache: &mut HashMap<DefId, Option<BTreeSet<VarId>>>,
) -> Option<BTreeSet<VarId>> {
    if let Some(cached) = cache.get(&root) {
        return cached.clone();
    }
    // A `.cfg` override changes the body that runs at a use site, so the
    // dependency walk must see the replacement's reads; otherwise an opaque
    // recursive helper can hide a live variable from the reduction rules.
    let redirect = super::super::cfg_def_redirects(program, cfg)?;

    struct Ctx<'a> {
        program: &'a Program,
        cfg: &'a Config,
        redirect: &'a super::super::CfgRedirects,
        visited_defs: HashSet<DefId>,
        visited_consts: HashSet<ConstId>,
        let_scopes: HashMap<DefId, (HashSet<LocalId>, bool)>,
        stack: Vec<(DefId, HashSet<LocalId>, bool)>,
        vars: BTreeSet<VarId>,
        budget: usize,
    }

    impl Ctx<'_> {
        fn is_allowed_builtin(b: B) -> bool {
            !matches!(b, B::Prime | B::Unchanged | B::Enabled) && b.metadata().effect == Effect::Pure
        }

        fn walk_bounds(&mut self, bounds: &[Bound], scope: &mut HashSet<LocalId>, in_except: bool) -> bool {
            for b in bounds {
                if !self.walk(&b.set, scope, in_except) {
                    return false;
                }
                scope.extend(b.vars.locals().iter().copied());
            }
            true
        }

        fn enqueue_def(&mut self, id: DefId) -> bool {
            let id = *self.redirect.defs.get(&id).unwrap_or(&id);
            // `Def = value`: the configured literal runs instead of the body,
            // so the definition reads no state variable.
            if self.redirect.values.contains_key(&id) {
                return true;
            }
            let d = &self.program.defs[id.idx()];
            if let Some(b) = d.builtin {
                if let Some((_, replacement)) = self.redirect.builtins.get(&b) {
                    return self.enqueue_def(*replacement);
                }
                return Self::is_allowed_builtin(b);
            }
            if self.visited_defs.insert(id) {
                let (base_scope, base_except) = self.let_scopes.get(&id).cloned().unwrap_or_default();
                self.stack.push((id, base_scope, base_except));
            }
            true
        }

        fn walk(&mut self, e: &Expr, scope: &HashSet<LocalId>, in_except: bool) -> bool {
            if self.budget == 0 {
                return false;
            }
            self.budget -= 1;
            match &*e.kind {
                ExprKind::Var(v) => {
                    self.vars.insert(*v);
                    true
                }
                ExprKind::Local(l) => scope.contains(l),
                ExprKind::At => in_except,
                ExprKind::Const(c) => {
                    if self.cfg.last_constant_subst(&self.program.consts[c.idx()].name).is_some() {
                        if self.program.consts[c.idx()].arity != 0 {
                            return false;
                        }
                        if self.visited_consts.insert(*c) {
                            let Some((_, terminal)) = super::super::resolve_const_subst_chain(self.program, self.cfg, *c) else {
                                return false;
                            };
                            match terminal {
                                ConstSubstTarget::PureBuiltin(b, _) => {
                                    if !Self::is_allowed_builtin(b) {
                                        return false;
                                    }
                                }
                                ConstSubstTarget::Const(_) => {}
                                ConstSubstTarget::Def(did) => {
                                    let d = &self.program.defs[did.idx()];
                                    if let Some(b) = d.builtin {
                                        if let Some((_, replacement)) = self.redirect.builtins.get(&b) {
                                            if !self.enqueue_def(*replacement) {
                                                return false;
                                            }
                                        } else if !Self::is_allowed_builtin(b) {
                                            return false;
                                        }
                                    } else if !self.enqueue_def(did) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                    true
                }
                ExprKind::InstVar { .. }
                | ExprKind::OpArg(_)
                | ExprKind::Lambda { .. }
                | ExprKind::QuantUnbounded { .. }
                | ExprKind::TemporalQuant { .. }
                | ExprKind::BoxAction { .. }
                | ExprKind::AngleAction { .. }
                | ExprKind::Fairness { .. } => false,
                ExprKind::Builtin { op, args } => {
                    let ok = match self.redirect.builtins.get(op) {
                        Some((_, replacement)) => self.enqueue_def(*replacement),
                        None => Self::is_allowed_builtin(*op),
                    };
                    ok && args.iter().all(|a| self.walk(a, scope, in_except))
                }
                ExprKind::Apply { op, args } => {
                    let ok = match op {
                        OpRef::Def(id) => self.enqueue_def(*id),
                        OpRef::Builtin(b) => match self.redirect.builtins.get(b) {
                            Some((_, replacement)) => self.enqueue_def(*replacement),
                            None => Self::is_allowed_builtin(*b),
                        },
                        OpRef::Const(_) | OpRef::Param(_) => false,
                    };
                    ok && args.iter().all(|a| self.walk(a, scope, in_except))
                }
                ExprKind::Let { defs, body } => {
                    for &d in defs {
                        self.let_scopes.insert(d, (scope.clone(), in_except));
                    }
                    self.walk(body, scope, in_except)
                }
                ExprKind::Quant { bounds, body, .. } | ExprKind::FnConstruct { bounds, body } => {
                    let mut inner = scope.clone();
                    self.walk_bounds(bounds, &mut inner, in_except) && self.walk(body, &inner, in_except)
                }
                ExprKind::SetMap { expr, bounds } => {
                    let mut inner = scope.clone();
                    self.walk_bounds(bounds, &mut inner, in_except) && self.walk(expr, &inner, in_except)
                }
                ExprKind::SetFilter { bound, pred } => {
                    if !self.walk(&bound.set, scope, in_except) {
                        return false;
                    }
                    let mut inner = scope.clone();
                    inner.extend(bound.vars.locals().iter().copied());
                    self.walk(pred, &inner, in_except)
                }
                ExprKind::Choose { vars, set, body } => {
                    if let Some(s) = set {
                        if !self.walk(s, scope, in_except) {
                            return false;
                        }
                    }
                    let mut inner = scope.clone();
                    inner.extend(vars.locals().iter().copied());
                    self.walk(body, &inner, in_except)
                }
                ExprKind::Except { base, updates } => {
                    if !self.walk(base, scope, in_except) {
                        return false;
                    }
                    for (path, rhs) in updates {
                        for key in path {
                            if let ExceptKey::Index(args) = key {
                                if !args.iter().all(|a| self.walk(a, scope, in_except)) {
                                    return false;
                                }
                            }
                        }
                        if !self.walk(rhs, scope, true) {
                            return false;
                        }
                    }
                    true
                }
                _ => {
                    let mut ok = true;
                    visit::children(e, &mut |c| {
                        if ok {
                            ok &= self.walk(c, scope, in_except);
                        }
                    });
                    ok
                }
            }
        }
    }

    let mut ctx = Ctx {
        program,
        cfg,
        redirect: &redirect,
        visited_defs: HashSet::from([root]),
        visited_consts: HashSet::new(),
        let_scopes: HashMap::new(),
        stack: vec![(root, HashSet::new(), false)],
        vars: BTreeSet::new(),
        budget: 2048,
    };

    while let Some((id, mut scope, in_except)) = ctx.stack.pop() {
        if ctx.visited_defs.len() > 64 {
            cache.insert(root, None);
            return None;
        }
        let d = &program.defs[id.idx()];
        if let Some(b) = d.builtin {
            if !Ctx::is_allowed_builtin(b) {
                cache.insert(root, None);
                return None;
            }
            continue;
        }
        scope.extend(d.params.iter().copied());
        let ok = match &d.kind {
            DefKind::Op(body) => ctx.walk(body, &scope, in_except),
            DefKind::Fn { bounds, body } => ctx.walk_bounds(bounds, &mut scope, in_except) && ctx.walk(body, &scope, in_except),
            DefKind::Pending => false,
        };
        if !ok {
            cache.insert(root, None);
            return None;
        }
    }

    cache.insert(root, Some(ctx.vars.clone()));
    Some(ctx.vars)
}

/// Whether call-by-name inlining of a strict call-by-value definition
/// (`Program::is_strict_call_def`) is guaranteed to evaluate every value
/// argument unconditionally, so partial or asymmetric arguments (such as
/// `1 \div 0` or `CHOOSE`) are never erased before totality or dependency
/// analysis.
pub(super) fn strict_call_preserves_args(program: &Program, d: &Def) -> bool {
    let DefKind::Op(body) = &d.kind else {
        return false;
    };
    d.params.iter().all(|&p| program.locals[p.idx()].arity > 0 || param_evaluated_unconditionally(program, body, p))
}

fn param_evaluated_unconditionally(program: &Program, e: &Expr, param: LocalId) -> bool {
    match &*e.kind {
        ExprKind::Local(l) => *l == param,
        ExprKind::And(es) | ExprKind::Or(es) => es.first().is_some_and(|a| param_evaluated_unconditionally(program, a, param)),
        ExprKind::If { cond, then, els } => {
            param_evaluated_unconditionally(program, cond, param)
                || (param_evaluated_unconditionally(program, then, param) && param_evaluated_unconditionally(program, els, param))
        }
        ExprKind::Quant { bounds, .. } | ExprKind::FnConstruct { bounds, .. } | ExprKind::SetMap { bounds, .. } => {
            bounds.first().is_some_and(|b| param_evaluated_unconditionally(program, &b.set, param))
        }
        ExprKind::SetFilter { bound, .. } => param_evaluated_unconditionally(program, &bound.set, param),
        ExprKind::Choose { set: Some(s), .. } => param_evaluated_unconditionally(program, s, param),
        ExprKind::Builtin { op, args } => match op {
            B::Implies | B::Not => args.first().is_some_and(|a| param_evaluated_unconditionally(program, a, param)),
            _ if op.is_strict_value_op() => args.iter().any(|a| param_evaluated_unconditionally(program, a, param)),
            _ => false,
        },
        ExprKind::Apply { op, args } => match op {
            OpRef::Builtin(b) => match b {
                B::Implies | B::Not => args.first().is_some_and(|a| param_evaluated_unconditionally(program, a, param)),
                _ if b.is_strict_value_op() => args.iter().any(|a| param_evaluated_unconditionally(program, a, param)),
                _ => false,
            },
            OpRef::Def(id) => {
                let d = &program.defs[id.idx()];
                if d.builtin.is_some_and(B::is_strict_value_op) || program.is_strict_call_def(*id) {
                    args.iter().any(|a| param_evaluated_unconditionally(program, a, param))
                } else {
                    false
                }
            }
            OpRef::Const(_) | OpRef::Param(_) => false,
        },
        ExprKind::Tuple(es) | ExprKind::SetEnum(es) => es.iter().any(|a| param_evaluated_unconditionally(program, a, param)),
        ExprKind::Record(fs) | ExprKind::RecordSet(fs) => fs.iter().any(|(_, a)| param_evaluated_unconditionally(program, a, param)),
        ExprKind::FnApp { func, args } => {
            param_evaluated_unconditionally(program, func, param) || args.iter().any(|a| param_evaluated_unconditionally(program, a, param))
        }
        ExprKind::Field { record, .. } => param_evaluated_unconditionally(program, record, param),
        ExprKind::Except { base, .. } => param_evaluated_unconditionally(program, base, param),
        ExprKind::FnSet { domain, range } => {
            param_evaluated_unconditionally(program, domain, param) || param_evaluated_unconditionally(program, range, param)
        }
        ExprKind::Let { body, .. } => param_evaluated_unconditionally(program, body, param),
        _ => false,
    }
}

#[cfg(test)]
mod domain_tests {
    use std::collections::HashMap;
    use std::sync::Arc;

    use tlx_front::cfg::{parse_cfg, Config};

    use super::super::super::{
        branches_with_if,
        domain::{Atom, Domain, Domains},
        symmetry_certificate_with_typed_groups_and_layout_with_oracle, CheckSpec, SymGroup,
    };
    use super::super::SymNormalizer;
    use crate::{
        hir::{Expr, ExprKind, OpRef, RootSymbol, VarId},
        visit, Program,
    };

    fn format_domain(d: &Domain) -> String {
        match d {
            Domain::Bottom => "Bottom".into(),
            Domain::Top => "Top".into(),
            Domain::Atoms(atoms) => {
                let parts: Vec<String> = atoms
                    .iter()
                    .map(|a| match a {
                        Atom::Num(n) => n.to_string(),
                        Atom::Str(s) => format!("{s:?}"),
                        Atom::Bool(b) => if *b { "TRUE" } else { "FALSE" }.into(),
                        Atom::Model(m) => format!("@{m}"),
                    })
                    .collect();
                format!("Atoms({{{}}})", parts.join(", "))
            }
            Domain::Integer(lo) => format!("Integer(>={lo})"),
            Domain::Set(inner) => format!("Set({})", format_domain(inner)),
            Domain::Seq(inner) => format!("Seq({})", format_domain(inner)),
            Domain::Record(fs) => {
                let parts: Vec<String> = fs.iter().map(|(k, v)| format!("{k}: {}", format_domain(v))).collect();
                format!("Record({})", parts.join(", "))
            }
            Domain::Records(rs) => {
                let parts: Vec<String> = rs
                    .iter()
                    .map(|fs| {
                        let inner: Vec<String> = fs.iter().map(|(k, v)| format!("{k}: {}", format_domain(v))).collect();
                        format!("{{{}}}", inner.join(", "))
                    })
                    .collect();
                format!("Records([{}])", parts.join(" | "))
            }
            Domain::Function(ks, range) => {
                let keys: Vec<String> = ks
                    .iter()
                    .map(|a| match a {
                        Atom::Num(n) => n.to_string(),
                        Atom::Str(s) => format!("{s:?}"),
                        Atom::Bool(b) => if *b { "TRUE" } else { "FALSE" }.into(),
                        Atom::Model(m) => format!("@{m}"),
                    })
                    .collect();
                format!("Function({{{}}} -> {})", keys.join(", "), format_domain(range))
            }
            Domain::Mapping(range) => format!("Mapping({})", format_domain(range)),
        }
    }

    fn infer_var_domains(program: &Program, cfg: &Config, init: &Expr, next: &Expr) -> Option<Vec<(Arc<str>, String)>> {
        let mut norm = SymNormalizer::with_config(program, cfg);
        let init_norm = norm.normalize(init)?;
        let next_norm = norm.normalize(next)?;
        let init_branches = branches_with_if(&init_norm)?;
        let next_branches = branches_with_if(&next_norm)?;
        let domains = Domains::infer(program, cfg, &init_branches, &next_branches)?;
        Some(program.vars.iter().zip(domains.vars.iter()).map(|(v, d)| (v.name.clone(), format_domain(d))).collect())
    }

    fn proves_var_membership(program: &Program, cfg: &Config, init: &Expr, next: &Expr, var: VarId, type_set: &Expr) -> Option<bool> {
        let mut norm = SymNormalizer::with_config(program, cfg);
        let init_norm = norm.normalize(init)?;
        let next_norm = norm.normalize(next)?;
        let set_norm = norm.normalize(type_set)?;
        let init_branches = branches_with_if(&init_norm)?;
        let next_branches = branches_with_if(&next_norm)?;
        let domains = Domains::infer(program, cfg, &init_branches, &next_branches)?;
        let dom = domains.vars.get(var.idx())?;
        Some(domains.belongs(dom, &set_norm))
    }

    fn load_module(name: &str, spec: &str) -> (tlx_testkit::TempDir, Program) {
        let dir = tlx_testkit::TempDir::new("sym-norm");
        let path = dir.write(&format!("{name}.tla"), spec);
        let mut p = Program::load(&path, &[]).unwrap();
        p.resolve_all_root();
        (dir, p)
    }

    fn root_call(p: &mut Program, name: &str) -> Expr {
        let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing def {name}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
    }

    fn var_id(p: &mut Program, name: &str) -> VarId {
        let Some(RootSymbol::Var(id)) = p.lookup_root(name) else { panic!("missing var {name}") };
        id
    }

    fn any_node(e: &Expr, pred: &mut impl FnMut(&Expr) -> bool) -> bool {
        if pred(e) {
            return true;
        }
        let mut found = false;
        visit::children(e, &mut |c| found |= any_node(c, pred));
        found
    }

    #[test]
    fn expands_let_case_other_and_instance_operators() {
        let dir = tlx_testkit::TempDir::new("sym-norm-inst");
        dir.write(
            "Sub.tla",
            r#"---- MODULE Sub ----
EXTENDS Naturals
VARIABLE v
Bump(x) == CASE x = 0 -> 1 [] x = 1 -> 2 [] OTHER -> 0
Step == LET next == Bump(v) IN v' = next
====
"#,
        );
        let main = r#"---- MODULE Main ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE pc
Init == pc = [p \in Proc |-> 0]
I(p) == INSTANCE Sub WITH v <- pc[p]
Step(p) == LET next == I(p)!Bump(pc[p]) IN pc' = [pc EXCEPT ![p] = next]
Next == \E p \in Proc : Step(p)
Inv == \A p \in Proc : pc[p] \in {0, 1, 2}
====
"#;
        let path = dir.write("Main.tla", main);
        let mut p = Program::load(&path, &[]).unwrap();
        p.resolve_all_root();
        let cfg = parse_cfg("CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

        let next_raw = root_call(&mut p, "Next");
        let init_raw = root_call(&mut p, "Init");
        let inv_raw = root_call(&mut p, "Inv");
        let next_norm = SymNormalizer::new(&p).normalize(&next_raw).expect("normalize Next");
        assert!(!any_node(&next_norm, &mut |e| matches!(&*e.kind, ExprKind::Let { .. } | ExprKind::Case { .. })));
        assert!(any_node(&next_norm, &mut |e| matches!(&*e.kind, ExprKind::If { .. })));

        let domains = infer_var_domains(&p, &cfg, &init_raw, &next_raw).unwrap();
        assert_eq!(domains[0].1, "Function({@p1, @p2, @p3} -> Atoms({0, 1, 2}))");

        let invs = [inv_raw];
        let groups = [SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()])];
        let cert = symmetry_certificate_with_typed_groups_and_layout_with_oracle(
            &p,
            &cfg,
            &init_raw,
            &next_raw,
            CheckSpec::invariants_only(&invs),
            &groups,
            None,
        );
        assert!(cert.is_some(), "CASE...OTHER + LET + INSTANCE should certify via EquivSymCertificate");
    }

    #[test]
    fn higher_order_lambda_and_op_arg_beta_reduce_and_certify() {
        let spec = r#"---- MODULE HigherOrder ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE flag
Apply(F(_), v) == F(v)
Neg(b) == ~b
Init == flag = [p \in Proc |-> FALSE]
FlipLambda(p) == flag' = [flag EXCEPT ![p] = Apply(LAMBDA b : ~b, @)]
FlipOpArg(p) == flag' = [flag EXCEPT ![p] = Apply(Neg, @)]
Next == \E p \in Proc : FlipLambda(p) \/ FlipOpArg(p)
Inv == \A p \in Proc : flag[p] \in BOOLEAN
====
"#;
        let (_dir, mut p) = load_module("HigherOrder", spec);
        let cfg = parse_cfg("CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
        let init_raw = root_call(&mut p, "Init");
        let next_raw = root_call(&mut p, "Next");
        let inv_raw = root_call(&mut p, "Inv");

        let next_norm = SymNormalizer::new(&p).normalize(&next_raw).unwrap();
        assert!(!any_node(&next_norm, &mut |e| matches!(&*e.kind, ExprKind::Lambda { .. } | ExprKind::OpArg(_))));

        let domains = infer_var_domains(&p, &cfg, &init_raw, &next_raw).unwrap();
        assert_eq!(domains[0].1, "Function({@p1, @p2, @p3} -> Atoms({FALSE, TRUE}))");

        let invs = [inv_raw];
        let groups = [SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()])];
        let cert = symmetry_certificate_with_typed_groups_and_layout_with_oracle(
            &p,
            &cfg,
            &init_raw,
            &next_raw,
            CheckSpec::invariants_only(&invs),
            &groups,
            None,
        );
        assert!(cert.is_some(), "higher-order LAMBDA/OpArg + boolean negation should certify");
    }

    #[test]
    fn cigarette_smokers_choose_one_lambda_normalizes_cleanly() {
        let spec = r#"---- MODULE SmokersNorm ----
CONSTANT Ingredients, Offers
VARIABLE smokers, dealer
ChooseOne(S, P(_)) == CHOOSE x \in S : P(x) /\ \A y \in S : P(y) => y = x
Init == /\ smokers = [r \in Ingredients |-> [smoking |-> FALSE]]
        /\ dealer \in Offers
Start == /\ dealer /= {}
         /\ smokers' = [r \in Ingredients |-> [smoking |-> {r} \cup dealer = Ingredients]]
         /\ dealer' = {}
Stop == /\ dealer = {}
        /\ LET r == ChooseOne(Ingredients, LAMBDA x : smokers[x].smoking)
           IN smokers' = [smokers EXCEPT ![r].smoking = FALSE]
        /\ dealer' \in Offers
Next == Start \/ Stop
====
"#;
        let (_dir, mut p) = load_module("SmokersNorm", spec);
        let cfg =
            parse_cfg("CONSTANTS Ingredients = {i1, i2, i3} Offers = {{i1, i2}, {i1, i3}, {i2, i3}}\nINIT Init\nNEXT Next\n").unwrap();
        let init_raw = root_call(&mut p, "Init");
        let next_raw = root_call(&mut p, "Next");
        let norm = SymNormalizer::new(&p).normalize(&next_raw).expect("ChooseOne with LAMBDA normalizes");
        assert!(!any_node(&norm, &mut |e| matches!(&*e.kind, ExprKind::Lambda { .. } | ExprKind::Let { .. })));
        let domains = infer_var_domains(&p, &cfg, &init_raw, &next_raw).unwrap();
        assert_eq!(domains[0].1, "Function({@i1, @i2, @i3} -> Record(smoking: Atoms({FALSE, TRUE})))");
        assert_eq!(domains[1].1, "Set(Atoms({@i1, @i2, @i3}))");
    }

    fn infer_domains_map(name: &str, spec: &str, cfg_src: &str) -> HashMap<String, String> {
        let (_dir, mut p) = load_module(name, spec);
        let cfg = parse_cfg(cfg_src).unwrap();
        let (init, next) = (root_call(&mut p, "Init"), root_call(&mut p, "Next"));
        infer_var_domains(&p, &cfg, &init, &next).unwrap().into_iter().map(|(k, v)| (k.to_string(), v)).collect()
    }

    fn proves_membership(name: &str, spec: &str, cfg_src: &str, var: &str, set_def: &str) -> Option<bool> {
        let (_dir, mut p) = load_module(name, spec);
        let cfg = parse_cfg(cfg_src).unwrap();
        let (init, next, v, s) = (root_call(&mut p, "Init"), root_call(&mut p, "Next"), var_id(&mut p, var), root_call(&mut p, set_def));
        proves_var_membership(&p, &cfg, &init, &next, v, &s)
    }

    #[test]
    fn domain_inference_handles_sets_sequences_domain_and_const_substs() {
        let spec = r#"---- MODULE DomainRich ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS Proc, Zero
ProcDef == Proc
VARIABLES pc, sset, flat, seqv, doms, cardv, mapv, pair_el, flag
Init == /\ pc = [p \in ProcDef |-> 0]
        /\ sset \in SUBSET ProcDef
        /\ flat = UNION {{p} : p \in ProcDef}
        /\ seqv = <<0, 1>>
        /\ doms = DOMAIN pc
        /\ cardv = Cardinality(sset)
        /\ mapv = ("a" :> 1) @@ ("b" :> 2)
        /\ pair_el = 0
        /\ flag = FALSE
Next == /\ \E p \in DOMAIN pc : pc' = [pc EXCEPT ![p] = @ + 1]
        /\ sset' \in (SUBSET ProcDef) \ {{}}
        /\ flat' = UNION {sset, {p \in ProcDef : pc[p] > 0}}
        /\ seqv' = Tail(Append(seqv, Head(seqv))) \o SubSeq(seqv, 1, 1)
        /\ doms' = DOMAIN pc \cap ProcDef
        /\ cardv' = Cardinality(flat) + (cardv % 3)
        /\ mapv' = [mapv EXCEPT !["a"] = 3]
        /\ \E <<a, b>> \in ProcDef \X (1..3) : pair_el' = b
        /\ flag' = (~flag /\ (cardv < 5))
Inv == /\ pc \in [Proc -> Nat]
       /\ sset \in SUBSET Proc
       /\ seqv \in Seq(Nat)
       /\ pair_el \in 0..3
       /\ flag \in BOOLEAN
====
"#;
        let cfg_src = "CONSTANTS Proc = {p1, p2} Zero = 0\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        let domains = infer_domains_map("DomainRich", spec, cfg_src);
        for (var, expected) in [
            ("pc", "Function({@p1, @p2} -> Integer(>=0))"),
            ("sset", "Set(Atoms({@p1, @p2}))"),
            ("flat", "Set(Atoms({@p1, @p2}))"),
            ("seqv", "Seq(Atoms({0, 1}))"),
            ("doms", "Set(Atoms({@p1, @p2}))"),
            ("cardv", "Integer(>=0)"),
            ("mapv", r#"Function({"a", "b"} -> Atoms({1, 2, 3}))"#),
            ("pair_el", "Atoms({0, 1, 2, 3})"),
            ("flag", "Atoms({FALSE, TRUE})"),
        ] {
            assert_eq!(domains[var], expected);
        }
        for (vname, set_src) in
            [("pc", "[Proc -> Nat]"), ("sset", "SUBSET Proc"), ("seqv", "Seq(Nat)"), ("pair_el", "0..3"), ("flag", "BOOLEAN")]
        {
            let check_spec = format!("{spec}\n").replace("====", &format!("CheckSet == {set_src}\n===="));
            assert_eq!(
                proves_membership("DomainRich", &check_spec, cfg_src, vname, "CheckSet"),
                Some(true),
                "expected {vname} \\in {set_src}"
            );
        }
    }

    #[test]
    fn domain_inference_const_subst_in_cfg_resolves_set_constant() {
        let spec = r#"---- MODULE ConstSubst ----
CONSTANTS Proc, p1, p2, p3
ProcVal == {p1, p2, p3}
VARIABLE pc
Init == pc = [p \in Proc |-> 0]
Next == \E p \in Proc : pc' = [pc EXCEPT ![p] = 1]
====
"#;
        let domains =
            infer_domains_map("ConstSubst", spec, "CONSTANTS p1 = p1 p2 = p2 p3 = p3\nCONSTANT Proc <- ProcVal\nINIT Init\nNEXT Next\n");
        assert_eq!(domains["pc"], "Function({@p1, @p2, @p3} -> Atoms({0, 1}))");
    }

    #[test]
    fn domain_inference_soundness_negative_tests() {
        let unconstrained =
            "---- MODULE Unconstrained ----\nVARIABLE x\nInit == x = 0\nNext == TRUE\nInv == x \\in {0, 1}\nCheckSet == {0, 1}\n====\n";
        let cfg1 = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        assert_eq!(infer_domains_map("Unconstrained", unconstrained, cfg1)["x"], "Top");
        assert_eq!(proves_membership("Unconstrained", unconstrained, cfg1, "x", "CheckSet"), Some(false));

        let singleton_map = "---- MODULE SingletonMap ----\nEXTENDS TLC\nCONSTANT Proc\nVARIABLE m\nInit == \\E p \\in Proc : m = (p :> 0)\nNext == m' = m\nCheckSet == [Proc -> {0}]\n====\n";
        let cfg2 = "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\n";
        assert_eq!(infer_domains_map("SingletonMap", singleton_map, cfg2)["m"], "Mapping(Atoms({0}))");
        assert_eq!(proves_membership("SingletonMap", singleton_map, cfg2, "m", "CheckSet"), Some(false));

        let choose_spec =
            "---- MODULE ChooseWidens ----\nCONSTANT Proc\nVARIABLE x\nInit == x = CHOOSE p \\in Proc : TRUE\nNext == x' = x\n====\n";
        assert_eq!(infer_domains_map("ChooseWidens", choose_spec, cfg2)["x"], "Top");

        let bad_types = "---- MODULE BadTypes ----\nEXTENDS Naturals\nVARIABLE n\nInit == n = 0\nNext == n' = 3\nBadUnion == Nat \\cup {\"bad\"}\nTooSmallRange == 0..2\n====\n";
        for check in ["BadUnion", "TooSmallRange"] {
            assert_eq!(
                proves_membership("BadTypes", bad_types, "INIT Init\nNEXT Next\n", "n", check),
                Some(false),
                "{check} must NOT be proved"
            );
        }

        let refused = "---- MODULE Refused ----\nEXTENDS Naturals, Sequences, TLC\nVARIABLE x\nRECURSIVE Fact(_)\nFact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)\nWithPrint == PrintT(x) /\\ x' = x\nWithRec == x' = Fact(2)\nWithEscapingLambda == x' = SelectSeq(<<1, 2>>, LAMBDA a : a > 1)\n====\n";
        let (_d5, mut p5) = load_module("Refused", refused);
        for op in ["WithPrint", "WithRec", "WithEscapingLambda"] {
            let raw = root_call(&mut p5, op);
            assert!(SymNormalizer::new(&p5).normalize(&raw).is_none(), "{op} must refuse normalization");
        }
    }

    #[test]
    fn corpus_specs_normalize_and_infer_structured_domains() {
        let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        for (spec_rel, cfg_rel, var_name, expected_prefix) in [
            ("../../tests/specs/PC1.tla", "../../tests/specs/PC1.cfg", "st", "Function({@p1, @p2}"),
            ("../../tests/specs/PC1.tla", "../../tests/specs/PC1.cfg", "msgs", "Set(Records("),
            ("../../tests/specs/PC1.tla", "../../tests/specs/PC1.cfg", "n", "Integer(>=0)"),
            ("../../tests/specs/NeonLowering.tla", "../../tests/specs/NeonLowering.cfg", "f", "Function({@a1, @a2}"),
            ("../../tests/specs/NeonLowering.tla", "../../tests/specs/NeonLowering.cfg", "h", "Mapping(Integer(>=0))"),
        ] {
            let tla = manifest.join(spec_rel);
            let cfg_text = std::fs::read_to_string(manifest.join(cfg_rel)).unwrap();
            let cfg = parse_cfg(&cfg_text).unwrap();
            let mut p = Program::load(&tla, &[]).unwrap();
            p.resolve_all_root();
            let (init, next) = (root_call(&mut p, "Init"), root_call(&mut p, "Next"));
            let domains = infer_var_domains(&p, &cfg, &init, &next).unwrap();
            let (_, dom) = domains.iter().find(|(n, _)| &**n == var_name).unwrap();
            assert!(dom.starts_with(expected_prefix), "{spec_rel}:{var_name} got {dom}, expected prefix {expected_prefix}");
        }
    }

    #[test]
    fn filtered_const_subst_is_not_treated_as_exact_set() {
        let spec = r#"---- MODULE FilteredConst ----
CONSTANT C
Filtered == {i \in {1, 2} : i = 1}
VARIABLES x, y, f
Init == x = 1 /\ y \in C /\ f = [k \in C |-> 0]
Next == x' \in {1, 2} /\ y' = y /\ f' = f
CheckC == C
====
"#;
        let cfg = "CONSTANT C <- Filtered\nINIT Init\nNEXT Next\n";
        assert_eq!(proves_membership("FilteredConst", spec, cfg, "x", "CheckC"), Some(false));
        let domains = infer_domains_map("FilteredConst", spec, cfg);
        assert_eq!(domains["y"], "Atoms({1, 2})");
        assert_eq!(domains["f"], "Mapping(Atoms({0}))");
    }

    #[test]
    fn init_membership_seeds_preserved_under_reversed_and_cyclic_equalities() {
        let cfg = "INIT Init\nNEXT Next\n";
        let rev_spec = "---- MODULE ReversedInitEq ----\nVARIABLES x, y\nInit == x \\in {1, 2} /\\ y = x\nNext == x' = 0 /\\ y' = 0\nZeroSet == {0}\n====\n";
        assert_eq!(proves_membership("ReversedInitEq", rev_spec, cfg, "x", "ZeroSet"), Some(false));
        for (name, spec, exp) in [
            ("ReversedInitEq", rev_spec, "Atoms({0, 1, 2})"),
            (
                "GuardInitEq",
                "---- MODULE GuardInitEq ----\nVARIABLES x, y\nInit == x \\in {1, 2} /\\ y \\in {1, 2} /\\ x = y\nNext == x' = 0 /\\ y' = 0\n====\n",
                "Atoms({0, 1, 2})",
            ),
            (
                "CycleInitEq",
                "---- MODULE CycleInitEq ----\nVARIABLES x, y\nInit == x = y /\\ y = x\nNext == x' = 0 /\\ y' = 0\n====\n",
                "Top",
            ),
        ] {
            let d = infer_domains_map(name, spec, cfg);
            assert_eq!((d["x"].as_str(), d["y"].as_str()), (exp, exp), "{name}");
        }

        let (mut vars, mut init_t, mut next_t) =
            (vec!["x0".into(), "x1".into()], vec!["x0 = 0".into(), "x1 = x0".into()], vec!["x0' = 0".into(), "x1' = 0".into()]);
        for i in 2..45 {
            vars.push(format!("x{i}"));
            init_t.push(format!("x{i} = x{} + x{}", i - 2, i - 1));
            next_t.push(format!("x{i}' = 0"));
        }
        let dag_spec = format!(
            "---- MODULE DagInitEq ----\nEXTENDS Naturals\nVARIABLES {}\nInit == {}\nNext == {}\n====\n",
            vars.join(", "),
            init_t.join(" /\\ "),
            next_t.join(" /\\ ")
        );
        let t0 = std::time::Instant::now();
        assert_eq!(infer_domains_map("DagInitEq", &dag_spec, cfg)["x44"], "Integer(>=0)");
        assert!(t0.elapsed().as_secs() < 5, "DAG grounding took too long: {:?}", t0.elapsed());

        let (mut cv, mut ci, mut cn) = (vec!["x0".into()], vec!["x0 = 0".into()], vec!["x0' = 0".into()]);
        for i in 1..200 {
            cv.push(format!("x{i}"));
            ci.push(format!("x{i} = x{}", i - 1));
            cn.push(format!("x{i}' = 0"));
        }
        let chain_spec = format!(
            "---- MODULE ChainInitEq ----\nVARIABLES {}\nInit == {}\nNext == {}\n====\n",
            cv.join(", "),
            ci.join(" /\\ "),
            cn.join(" /\\ ")
        );
        let t1 = std::time::Instant::now();
        assert_eq!(infer_domains_map("ChainInitEq", &chain_spec, cfg)["x60"], "Atoms({0})");
        assert!(t1.elapsed().as_secs() < 5, "200-var chain took too long: {:?}", t1.elapsed());
    }
}
