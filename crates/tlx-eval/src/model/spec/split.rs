//! Splitting a `SPECIFICATION` formula into `Init`, `[][Next]_vars`, and
//! temporal conjuncts (matching TLC's `SpecProcessor.processConfigSpec`).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;

use crate::env::Env;
use crate::error::{EResult, EvalError};
use crate::interp::Interp;

use super::{bind_op_args, resolve_op, try_is_action_free_in, try_is_temporal_expr_in, ResolvedOp};

/// Split `Init /\ [][Next]_vars /\ fairness` into its parts: `next` is
/// `(Next, vars, within)`, `within` the INSTANCE statement if
/// `[][Next]_vars` was found under the substitutions of an instance (TLC's
/// SpecProcessor then wraps Next in them: one unnamed action located there,
/// see `Interp::split_actions`); the temporal conjuncts other than
/// `[][Next]_vars` (fairness, ...) go to `temporal`; the initial parts to
/// `inits`, each with the INSTANCE statement it is under. `under`: the
/// INSTANCE statement `e` is under, if any. A labelled expression is SANY's
/// `LabelNode`, which `SpecProcessor.processConfigSpec` does not decompose:
/// it stays one initial part (if state-level) or one temporal conjunct.
type NextPart = (Expr, Expr, Option<Span>);

/// Maximum cumulative steps, substituted AST nodes, and emitted conjuncts
/// allowed during `split_spec` before rejecting the specification (`CODE-15`).
const MAX_SPLIT_SPEC_STEPS: usize = 65_536;

struct SplitBudget {
    remaining: usize,
}

impl SplitBudget {
    fn new() -> Self {
        Self { remaining: MAX_SPLIT_SPEC_STEPS }
    }

    fn charge(&mut self, n: usize, span: Span) -> EResult<()> {
        if n > self.remaining || tlx_base::stack::low() {
            self.remaining = 0;
            return Err(EvalError::at(
                "TLC cannot handle the temporal formula because specification splitting exceeds the maximum supported size.",
                span,
            ));
        }
        self.remaining -= n;
        Ok(())
    }
}

fn expr_size_bounded(prog: &tlx_sema::Program, e: &Expr, limit: usize) -> usize {
    let mut count = 0usize;
    let _ = tlx_sema::visit::any_in_expr(prog, e, &mut |_| {
        if tlx_base::stack::low() {
            count = limit.saturating_add(1);
            return true;
        }
        count += 1;
        count > limit
    });
    count
}

pub(in crate::model) fn split_spec(
    ip: &Interp,
    e: &Expr,
    under: Option<Span>,
    inits: &mut Vec<(Expr, Option<Span>)>,
    next: &mut Option<NextPart>,
    temporal: &mut Vec<(Expr, Env)>,
) -> EResult<()> {
    let mut budget = SplitBudget::new();
    let mut phase = SpecPhase::Top { inits, next, temporal };
    walk_spec(ip, e, &Env::EMPTY, under, &mut phase, &mut budget)
}

/// Phase-specific behavior for the single environment-aware `SPECIFICATION`
/// conjunct dispatcher [`walk_spec`] (`CODE-08`):
/// - `Top`: original top-level walk in `Env::EMPTY`; validates `[]` operands,
///   emits direct `Init`/`Next`/temporal parts, and delegates parameterized
///   calls to `ScanOriginal` + (only if needed) `ExtractUnfolded`.
/// - `ScanOriginal`: original-expression scan inside a parameterized call;
///   validates `[]` operands and retains `(Expr, Env)` temporal conjuncts
///   without substituting 0-ary `LazyValue`s, while recording whether `Init`
///   or a syntactic `[][A]_v` `Next` was seen.
/// - `ExtractUnfolded`: post-`unfold` pass that emits only closed `Init`/`Next`
///   parts directly into the caller's buffers, with no box revalidation and no
///   throwaway temporal list.
enum SpecPhase<'a> {
    Top { inits: &'a mut Vec<(Expr, Option<Span>)>, next: &'a mut Option<NextPart>, temporal: &'a mut Vec<(Expr, Env)> },
    ScanOriginal { saw_init: bool, has_next: bool, temporal: Vec<(Expr, Env)> },
    ExtractUnfolded { inits: &'a mut Vec<(Expr, Option<Span>)>, next: &'a mut Option<NextPart>, allow_next: bool },
}

impl SpecPhase<'_> {
    fn validate_box(&self) -> bool {
        !matches!(self, Self::ExtractUnfolded { .. })
    }

    fn has_next(&self) -> bool {
        match self {
            Self::Top { next, .. } => next.is_some(),
            Self::ScanOriginal { has_next, .. } => *has_next,
            Self::ExtractUnfolded { next, allow_next, .. } => !*allow_next || next.is_some(),
        }
    }

    fn push_init(&mut self, e: &Expr, under: Option<Span>) {
        match self {
            Self::Top { inits, .. } | Self::ExtractUnfolded { inits, .. } => inits.push((e.clone(), under)),
            Self::ScanOriginal { saw_init, .. } => *saw_init = true,
        }
    }

    fn take_next(&mut self, action: &Expr, sub: &Expr, under: Option<Span>) {
        match self {
            Self::Top { next, .. } | Self::ExtractUnfolded { next, .. } => **next = Some((action.clone(), sub.clone(), under)),
            Self::ScanOriginal { has_next, .. } => *has_next = true,
        }
    }

    fn push_temporal(&mut self, e: &Expr, env: &Env) {
        match self {
            Self::Top { temporal, .. } => temporal.push((e.clone(), env.clone())),
            Self::ScanOriginal { temporal, .. } => temporal.push((e.clone(), env.clone())),
            Self::ExtractUnfolded { .. } => {}
        }
    }

    fn on_unexpanded_temporal_apply(&mut self, ip: &Interp, e: &Expr, env: &Env, budget: &mut SplitBudget) -> EResult<()> {
        if has_non_temporal_or_next_conjunct(ip, e, env, !self.has_next(), budget, &mut Vec::new(), &mut Vec::new())? {
            return Err(EvalError::at(
                "TLC cannot handle the temporal formula because a parameterized specification operator mixing initial/next and temporal conjuncts could not be expanded.",
                e.span,
            ));
        }
        self.push_temporal(e, env);
        Ok(())
    }

    fn on_temporal_apply(
        &mut self,
        ip: &Interp,
        e: &Expr,
        env: &Env,
        (op, args): (OpRef, &[Expr]),
        under: Option<Span>,
        budget: &mut SplitBudget,
    ) -> EResult<()> {
        match self {
            Self::Top { inits, next, temporal } => {
                if let ResolvedOp::Def { id, params, body, base_env } = resolve_op(ip, op, env) {
                    if under.is_none() && !ip.is_recursive(id) && params.len() == args.len() {
                        let env2 = bind_op_args(ip, &ip.prog.defs[id.idx()].name, params, args, base_env, env)?;
                        let under2 = under.or_else(|| ip.prog.def_instance(id).map(|(_, at)| at));
                        let mut scan = SpecPhase::ScanOriginal { saw_init: false, has_next: next.is_some(), temporal: Vec::new() };
                        walk_spec(ip, body, &env2, under2, &mut scan, budget)?;
                        let SpecPhase::ScanOriginal { saw_init, has_next, temporal: scanned } = scan else { unreachable!() };
                        let found_next = has_next && next.is_none();
                        if !saw_init && !found_next {
                            temporal.extend(scanned);
                            return Ok(());
                        }
                        if let Some(unfolded) = unfold(ip, id, args, budget)? {
                            let mut extract = SpecPhase::ExtractUnfolded { inits, next, allow_next: found_next };
                            walk_spec(ip, &unfolded, &Env::EMPTY, under2, &mut extract, budget)?;
                            temporal.extend(scanned);
                            return Ok(());
                        }
                    }
                    return self.on_unexpanded_temporal_apply(ip, e, env, budget);
                }
                self.push_temporal(e, env);
                Ok(())
            }
            Self::ScanOriginal { .. } => match resolve_op(ip, op, env) {
                ResolvedOp::Def { id, params, body, base_env } if under.is_none() && !ip.is_recursive(id) && params.len() == args.len() => {
                    let env2 = bind_op_args(ip, &ip.prog.defs[id.idx()].name, params, args, base_env, env)?;
                    let under2 = under.or_else(|| ip.prog.def_instance(id).map(|(_, at)| at));
                    walk_spec(ip, body, &env2, under2, self, budget)
                }
                ResolvedOp::Lambda(lam) if under.is_none() && lam.params.len() == args.len() => {
                    let env2 = bind_op_args(ip, "LAMBDA", &lam.params, args, lam.env.clone(), env)?;
                    walk_spec(ip, &lam.body, &env2, under, self, budget)
                }
                _ => self.on_unexpanded_temporal_apply(ip, e, env, budget),
            },
            Self::ExtractUnfolded { .. } => {
                if let ResolvedOp::Def { id, .. } = resolve_op(ip, op, env) {
                    if under.is_none() && !ip.is_recursive(id) {
                        if let Some(unfolded) = unfold(ip, id, args, budget)? {
                            let under2 = under.or_else(|| ip.prog.def_instance(id).map(|(_, at)| at));
                            return walk_spec(ip, &unfolded, &Env::EMPTY, under2, self, budget);
                        }
                    }
                    return self.on_unexpanded_temporal_apply(ip, e, env, budget);
                }
                Ok(())
            }
        }
    }
}

/// Shared environment-aware `SPECIFICATION` conjunct dispatcher (`CODE-08`):
/// decides where labels stop decomposition, descends through conjunctions,
/// `LET`s, call-by-name `Local`s, and 0-ary temporal definitions, validates
/// `[]` operands on the original AST, and claims the first syntactic
/// `[][A]_v` as `Next`.
fn walk_spec(ip: &Interp, e: &Expr, env: &Env, under: Option<Span>, phase: &mut SpecPhase<'_>, budget: &mut SplitBudget) -> EResult<()> {
    budget.charge(1, e.span)?;
    let classify_leaf = |phase: &mut SpecPhase<'_>| -> EResult<()> {
        if try_is_temporal_expr_in(ip, e, env)? {
            phase.push_temporal(e, env);
        } else {
            phase.push_init(e, under);
        }
        Ok(())
    };
    if e.labeled {
        return classify_leaf(phase);
    }
    match &*e.kind {
        ExprKind::And(es) => es.iter().try_for_each(|c| walk_spec(ip, c, env, under, phase, budget)),
        ExprKind::Let { body, .. } => walk_spec(ip, body, env, under, phase, budget),
        ExprKind::Local(l) => match env.lookup(*l).and_then(|b| b.by_name(&ip.prog)) {
            Some((target, target_env)) => walk_spec(ip, target, target_env, under, phase, budget),
            None => classify_leaf(phase),
        },
        ExprKind::Const(c) => match resolve_op(ip, OpRef::Const(*c), env) {
            ResolvedOp::Def { id, params: [], body, base_env } if try_is_temporal_expr_in(ip, body, &base_env)? => {
                let under = under.or_else(|| ip.prog.def_instance(id).map(|(_, at)| at));
                walk_spec(ip, body, &base_env, under, phase, budget)
            }
            _ => {
                phase.push_init(e, under);
                Ok(())
            }
        },
        ExprKind::Apply { op, args } => {
            if !try_is_temporal_expr_in(ip, e, env)? {
                phase.push_init(e, under);
                return Ok(());
            }
            if args.is_empty() {
                if let ResolvedOp::Def { id, params: [], body, base_env } = resolve_op(ip, *op, env) {
                    let under = under.or_else(|| ip.prog.def_instance(id).map(|(_, at)| at));
                    return walk_spec(ip, body, &base_env, under, phase, budget);
                }
            }
            phase.on_temporal_apply(ip, e, env, (*op, args), under, budget)
        }
        ExprKind::Builtin { op: B::Always, args } => {
            if phase.validate_box() {
                check_spec_box_arg(ip, &args[0])?;
            }
            match &*args[0].kind {
                ExprKind::BoxAction { action, sub } if !phase.has_next() => phase.take_next(action, sub, under),
                _ => phase.push_temporal(e, env),
            }
            Ok(())
        }
        ExprKind::Fairness { .. } | ExprKind::Builtin { op: B::Eventually | B::LeadsTo, .. } | ExprKind::TemporalQuant { .. } => {
            phase.push_temporal(e, env);
            Ok(())
        }
        _ => classify_leaf(phase),
    }
}

/// Whether `e` corresponds to a SANY `OpApplNode` (as opposed to `LetInNode`,
/// `LabelNode`, or literal `NumeralNode`/`DecimalNode`/`StringNode`).
fn is_sany_op_appl(e: &Expr) -> bool {
    !e.labeled
        && !matches!(&*e.kind, ExprKind::Let { .. } | ExprKind::Num(_) | ExprKind::BigNum(_) | ExprKind::Decimal(_) | ExprKind::Str(_))
}

/// Match TLC `SpecProcessor.processConfigSpec`'s `OPC_box` static-level check
/// (bytecodes 603–638): top-level `[]arg` in a `SPECIFICATION` rejects any
/// SANY `OpApplNode` operand whose static level (without substituting
/// call-by-name `LazyValue`s) is `<= 1` (constant, state predicate, or bare
/// formal parameter), while non-`OpApplNode` operands (`LET ... IN ...`,
/// `L :: ...`) skip this check and flow into `temporal`.
fn check_spec_box_arg(ip: &Interp, arg: &Expr) -> EResult<()> {
    if is_sany_op_appl(arg) && try_is_action_free_in(ip, arg, &Env::EMPTY)? {
        return Err(EvalError::at("TLC cannot handle the temporal formula.", arg.span));
    }
    Ok(())
}

/// The state variables that the subscript `sub` of the next-state relation
/// does not seem to contain (TLC's warning): those not among its
/// components, found as TLC's `SubscriptCollector` does, through tuples,
/// definitions, LET and instantiation; other expressions are ignored.
pub(in crate::model) fn vars_not_in_subscript(ip: &Interp, sub: &Expr) -> Vec<VarId> {
    /// The arguments of the definitions entered (for their parameters),
    /// each to be looked at in the scope it was found in.
    struct Scope<'a> {
        args: Vec<(LocalId, &'a Expr)>,
        up: Option<&'a Scope<'a>>,
    }
    fn collect<'a>(ip: &'a Interp, e: &'a Expr, scope: &Scope<'a>, depth: u32, out: &mut Vec<VarId>) {
        if depth > 64 {
            return;
        }
        match &*e.kind {
            ExprKind::Var(v) => out.push(*v),
            ExprKind::Tuple(es) => es.iter().for_each(|c| collect(ip, c, scope, depth + 1, out)),
            ExprKind::Let { body, .. } => collect(ip, body, scope, depth + 1, out),
            ExprKind::Local(l) => {
                if let (Some((_, arg)), Some(up)) = (scope.args.iter().find(|(p, _)| p == l), scope.up) {
                    collect(ip, arg, up, depth + 1, out);
                }
            }
            ExprKind::Apply { op: OpRef::Def(d), args } => {
                let d = ip.redirect_def(*d);
                if ip.has_def_value(d) {
                    return;
                }
                let def = &ip.prog.defs[d.idx()];
                if let DefKind::Op(body) = &def.kind {
                    let inner = Scope { args: def.params.iter().copied().zip(args.iter()).collect(), up: Some(scope) };
                    collect(ip, body, &inner, depth + 1, out);
                }
            }
            _ => {}
        }
    }
    let mut found = Vec::new();
    collect(ip, sub, &Scope { args: Vec::new(), up: None }, 0, &mut found);
    (0..ip.prog.vars.len()).map(|i| VarId(i as u32)).filter(|v| !found.contains(v)).collect()
}

/// Whether `e` (evaluated in `env`) contains any conjunct that must be split
/// into `Init` (non-temporal) or `Next` (`[][A]_v` when `need_next` is true).
/// Used when `unfold` cannot lower a parameterized temporal operator into a
/// standalone HIR expression so pure temporal wrappers stay intact while mixed
/// bodies fail closed before exploration instead of dropping Init/Next parts.
fn has_non_temporal_or_next_conjunct(
    ip: &Interp,
    e: &Expr,
    env: &Env,
    need_next: bool,
    budget: &mut SplitBudget,
    seen_defs: &mut Vec<DefId>,
    seen_lambdas: &mut Vec<usize>,
) -> EResult<bool> {
    budget.charge(1, e.span)?;
    if e.labeled {
        return Ok(!try_is_temporal_expr_in(ip, e, env)?);
    }
    match &*e.kind {
        ExprKind::And(es) => {
            for c in es {
                if has_non_temporal_or_next_conjunct(ip, c, env, need_next, budget, seen_defs, seen_lambdas)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        ExprKind::Let { body, .. } => has_non_temporal_or_next_conjunct(ip, body, env, need_next, budget, seen_defs, seen_lambdas),
        ExprKind::If { then, els, .. } => Ok(has_non_temporal_or_next_conjunct(ip, then, env, need_next, budget, seen_defs, seen_lambdas)?
            || has_non_temporal_or_next_conjunct(ip, els, env, need_next, budget, seen_defs, seen_lambdas)?),
        ExprKind::Local(l) => match env.lookup(*l).and_then(|b| b.by_name(&ip.prog)) {
            Some((e2, env2)) => has_non_temporal_or_next_conjunct(ip, e2, env2, need_next, budget, seen_defs, seen_lambdas),
            None => Ok(true),
        },
        ExprKind::Builtin { op: B::Always, args } => match &*args[0].kind {
            ExprKind::BoxAction { .. } => Ok(need_next),
            _ => Ok(false),
        },
        ExprKind::Fairness { .. }
        | ExprKind::Builtin { op: B::Eventually | B::LeadsTo | B::WhilePlus, .. }
        | ExprKind::TemporalQuant { .. } => Ok(false),
        ExprKind::Const(c) => match resolve_op(ip, OpRef::Const(*c), env) {
            ResolvedOp::Def { id, params: [], body, base_env } => {
                if !try_is_temporal_expr_in(ip, body, &base_env)? {
                    return Ok(true);
                }
                if seen_defs.contains(&id) {
                    return Ok(false);
                }
                seen_defs.push(id);
                let res = has_non_temporal_or_next_conjunct(ip, body, &base_env, need_next, budget, seen_defs, seen_lambdas);
                seen_defs.pop();
                res
            }
            _ => Ok(true),
        },
        ExprKind::Apply { op, args } => {
            if !try_is_temporal_expr_in(ip, e, env)? {
                return Ok(true);
            }
            match resolve_op(ip, *op, env) {
                ResolvedOp::Def { id, params, body, base_env } => {
                    if seen_defs.contains(&id) {
                        return Ok(false);
                    }
                    let env2 = bind_op_args(ip, &ip.prog.defs[id.idx()].name, params, args, base_env, env)?;
                    seen_defs.push(id);
                    let res = has_non_temporal_or_next_conjunct(ip, body, &env2, need_next, budget, seen_defs, seen_lambdas);
                    seen_defs.pop();
                    res
                }
                ResolvedOp::Lambda(lam) => {
                    let ptr = Arc::as_ptr(lam) as usize;
                    if seen_lambdas.contains(&ptr) {
                        return Ok(false);
                    }
                    let env2 = bind_op_args(ip, "LAMBDA", &lam.params, args, lam.env.clone(), env)?;
                    seen_lambdas.push(ptr);
                    let res = has_non_temporal_or_next_conjunct(ip, &lam.body, &env2, need_next, budget, seen_defs, seen_lambdas);
                    seen_lambdas.pop();
                    res
                }
                _ => Ok(false),
            }
        }
        _ => Ok(!try_is_temporal_expr_in(ip, e, env)?),
    }
}

/// The body of definition `d` (after cfg redirection) applied to `args`,
/// with the arguments substituted for the parameters; operator arguments
/// (`F(_)` parameters given a definition or a LAMBDA) are applied in place,
/// and non-recursive `LET` operators capturing substituted parameters are
/// inlined under `budget`. `Ok(None)` for a definition without a TLA+ body
/// (native, cfg value) or when a capturing `LET` definition is recursive or a
/// `DefKind::Fn`. Returns `Err` if substitution exceeds `budget` (`CODE-15`).
fn unfold(ip: &Interp, d: DefId, args: &[Expr], budget: &mut SplitBudget) -> EResult<Option<Expr>> {
    let Some((d, body)) = ip.plain_op_body(d) else { return Ok(None) };
    let def = &ip.prog.defs[d.idx()];
    if def.params.len() != args.len() || ip.has_def_value(d) {
        return Ok(None);
    }
    let map: HashMap<LocalId, Expr> = def.params.iter().copied().zip(args.iter().cloned()).collect();
    let body_sz = expr_size_bounded(&ip.prog, body, budget.remaining);
    budget.charge(body_sz, body.span)?;
    let mut out = body.clone();
    let mut let_defs = HashSet::new();
    let mut seen_lets = Vec::new();
    Ok(subst_in(ip, &mut out, &map, &mut let_defs, &mut seen_lets, &[], budget)?.then_some(out))
}

struct SpecSubst<'a> {
    ip: &'a Interp,
    map: &'a HashMap<LocalId, Expr>,
    let_defs: &'a mut HashSet<DefId>,
    seen_lets: &'a mut Vec<DefId>,
    budget: &'a mut SplitBudget,
    overflowed: Option<EvalError>,
}

impl SpecSubst<'_> {
    fn charge_expr(&mut self, expr: &Expr, span: Span) -> bool {
        let sz = expr_size_bounded(&self.ip.prog, expr, self.budget.remaining);
        if let Err(err) = self.budget.charge(sz, span) {
            self.overflowed = Some(err);
            return false;
        }
        true
    }

    fn finish_sub(&mut self, res: EResult<bool>, expr: Expr) -> tlx_sema::visit::RewriteAction {
        match res {
            Ok(true) => tlx_sema::visit::RewriteAction::Replace(expr),
            Ok(false) => tlx_sema::visit::RewriteAction::Abort,
            Err(err) => {
                self.overflowed = Some(err);
                tlx_sema::visit::RewriteAction::Abort
            }
        }
    }

    fn rewrite_let(&mut self, defs: &[DefId], body: &Expr, span: Span, shadowed: &[LocalId]) -> tlx_sema::visit::RewriteAction {
        if let Err(err) = self.budget.charge(defs.len(), span) {
            self.overflowed = Some(err);
            return tlx_sema::visit::RewriteAction::Abort;
        }
        let local_set: HashSet<DefId> = defs.iter().copied().collect();
        let mut capturing: HashSet<DefId> = HashSet::new();
        let mut rev_deps: HashMap<DefId, Vec<DefId>> = HashMap::new();
        let prog = &self.ip.prog;
        let map = self.map;
        let let_defs = &*self.let_defs;
        for &d in defs {
            let def_params = &prog.defs[d.idx()].params;
            let hit = tlx_sema::visit::any_in_def(prog, d, &mut |node| {
                if let Err(err) = self.budget.charge(1, node.span) {
                    self.overflowed = Some(err);
                    return true;
                }
                match &*node.kind {
                    ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) | ExprKind::Apply { op: OpRef::Param(l), .. }
                        if !shadowed.contains(l) && !def_params.contains(l) && map.contains_key(l) =>
                    {
                        true
                    }
                    ExprKind::Apply { op: OpRef::Def(t), .. } | ExprKind::OpArg(OpRef::Def(t)) => {
                        if let_defs.contains(t) {
                            return true;
                        }
                        if local_set.contains(t) {
                            let callers = rev_deps.entry(*t).or_default();
                            if callers.last() != Some(&d) {
                                callers.push(d);
                            }
                        }
                        false
                    }
                    _ => false,
                }
            });
            if self.overflowed.is_some() {
                return tlx_sema::visit::RewriteAction::Abort;
            }
            if hit {
                capturing.insert(d);
            }
        }
        let mut queue: Vec<DefId> = capturing.iter().copied().collect();
        while let Some(cur) = queue.pop() {
            if let Some(callers) = rev_deps.get(&cur) {
                for &caller in callers {
                    if let Err(err) = self.budget.charge(1, span) {
                        self.overflowed = Some(err);
                        return tlx_sema::visit::RewriteAction::Abort;
                    }
                    if capturing.insert(caller) {
                        queue.push(caller);
                    }
                }
            }
        }
        if capturing.is_empty() {
            return tlx_sema::visit::RewriteAction::Keep;
        }
        for &d in &capturing {
            if self.ip.has_def_value(d) || !matches!(self.ip.prog.defs[d.idx()].kind, DefKind::Op(_)) {
                return tlx_sema::visit::RewriteAction::Abort;
            }
        }
        let mut added = Vec::with_capacity(capturing.len());
        for &d in &capturing {
            if self.let_defs.insert(d) {
                added.push(d);
            }
        }
        let mut new_body = body.clone();
        let res = subst_in(self.ip, &mut new_body, self.map, self.let_defs, self.seen_lets, shadowed, self.budget);
        for d in added {
            self.let_defs.remove(&d);
        }
        let remaining: Vec<DefId> = defs.iter().copied().filter(|d| !capturing.contains(d)).collect();
        let replaced = if remaining.is_empty() { new_body } else { Expr::new(ExprKind::Let { defs: remaining, body: new_body }, span) };
        self.finish_sub(res, replaced)
    }

    fn rewrite_let_apply(&mut self, d: DefId, args: &[Expr], span: Span, shadowed: &[LocalId]) -> tlx_sema::visit::RewriteAction {
        let def = &self.ip.prog.defs[d.idx()];
        let DefKind::Op(let_body) = &def.kind else {
            return tlx_sema::visit::RewriteAction::Abort;
        };
        if def.params.len() != args.len() || self.seen_lets.contains(&d) {
            return tlx_sema::visit::RewriteAction::Abort;
        }
        let mut rewritten_args = args.to_vec();
        for a in &mut rewritten_args {
            match subst_in(self.ip, a, self.map, self.let_defs, self.seen_lets, shadowed, self.budget) {
                Ok(true) => {}
                Ok(false) => return tlx_sema::visit::RewriteAction::Abort,
                Err(err) => {
                    self.overflowed = Some(err);
                    return tlx_sema::visit::RewriteAction::Abort;
                }
            }
        }
        if !self.charge_expr(let_body, span) {
            return tlx_sema::visit::RewriteAction::Abort;
        }
        let mut expanded = let_body.clone();
        self.seen_lets.push(d);
        let res = if def.params.is_empty() {
            subst_in(self.ip, &mut expanded, self.map, self.let_defs, self.seen_lets, shadowed, self.budget)
        } else {
            let mut inner = self.map.clone();
            for (p, a) in def.params.iter().copied().zip(rewritten_args) {
                inner.insert(p, a);
            }
            subst_in(self.ip, &mut expanded, &inner, self.let_defs, self.seen_lets, shadowed, self.budget)
        };
        self.seen_lets.pop();
        self.finish_sub(res, expanded)
    }

    fn rewrite_let_op_arg(&mut self, d: DefId, span: Span, shadowed: &[LocalId]) -> tlx_sema::visit::RewriteAction {
        let def = &self.ip.prog.defs[d.idx()];
        let DefKind::Op(let_body) = &def.kind else {
            return tlx_sema::visit::RewriteAction::Abort;
        };
        if def.params.is_empty() || self.seen_lets.contains(&d) || !self.charge_expr(let_body, span) {
            return tlx_sema::visit::RewriteAction::Abort;
        }
        let mut lam_shadowed = shadowed.to_vec();
        lam_shadowed.extend_from_slice(&def.params);
        let mut expanded = let_body.clone();
        self.seen_lets.push(d);
        let res = subst_in(self.ip, &mut expanded, self.map, self.let_defs, self.seen_lets, &lam_shadowed, self.budget);
        self.seen_lets.pop();
        self.finish_sub(res, Expr::new(ExprKind::Lambda { params: def.params.clone(), body: expanded }, span))
    }
}

impl tlx_sema::visit::LocalRewriter for SpecSubst<'_> {
    fn pre(&mut self, e: &Expr, shadowed: &[LocalId], _depth: usize) -> tlx_sema::visit::RewriteAction {
        if self.overflowed.is_some() {
            return tlx_sema::visit::RewriteAction::Abort;
        }
        if let Err(err) = self.budget.charge(1, e.span) {
            self.overflowed = Some(err);
            return tlx_sema::visit::RewriteAction::Abort;
        }
        match &*e.kind {
            ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) if !shadowed.contains(l) => match self.map.get(l) {
                None => tlx_sema::visit::RewriteAction::Keep,
                Some(r) => {
                    if !self.charge_expr(r, e.span) {
                        return tlx_sema::visit::RewriteAction::Abort;
                    }
                    tlx_sema::visit::RewriteAction::Replace(r.clone())
                }
            },
            ExprKind::Let { defs, body } => self.rewrite_let(defs, body, e.span, shadowed),
            ExprKind::Apply { op: OpRef::Def(d), args } if self.let_defs.contains(d) => self.rewrite_let_apply(*d, args, e.span, shadowed),
            ExprKind::OpArg(OpRef::Def(d)) if self.let_defs.contains(d) => self.rewrite_let_op_arg(*d, e.span, shadowed),
            _ => tlx_sema::visit::RewriteAction::Keep,
        }
    }

    fn apply_param(&mut self, l: LocalId, args: &mut Vec<Expr>, span: Span, shadowed: &[LocalId]) -> tlx_sema::visit::RewriteAction {
        if self.overflowed.is_some() {
            return tlx_sema::visit::RewriteAction::Abort;
        }
        let Some(r) = self.map.get(&l) else {
            return tlx_sema::visit::RewriteAction::Keep;
        };
        match &*r.kind {
            ExprKind::OpArg(op) => {
                tlx_sema::visit::RewriteAction::Replace(Expr::new(ExprKind::Apply { op: *op, args: std::mem::take(args) }, span))
            }
            ExprKind::Lambda { params, body } if params.len() == args.len() => {
                if !self.charge_expr(body, span) {
                    return tlx_sema::visit::RewriteAction::Abort;
                }
                let inner: HashMap<LocalId, Expr> = params.iter().copied().zip(std::mem::take(args)).collect();
                let mut b = body.clone();
                let res = subst_in(self.ip, &mut b, &inner, self.let_defs, self.seen_lets, shadowed, self.budget);
                self.finish_sub(res, b)
            }
            _ => tlx_sema::visit::RewriteAction::Abort,
        }
    }
}

/// Substitute `map` in `e` (see `unfold`), inlining non-recursive capturing
/// `LET` operator definitions tracked in `let_defs`; `Ok(false)` if an
/// operator parameter or capturing `LET` definition cannot be lowered; `Err`
/// if `budget` is exceeded.
fn subst_in(
    ip: &Interp,
    e: &mut Expr,
    map: &HashMap<LocalId, Expr>,
    let_defs: &mut HashSet<DefId>,
    seen_lets: &mut Vec<DefId>,
    outer_shadowed: &[LocalId],
    budget: &mut SplitBudget,
) -> EResult<bool> {
    let mut shadowed = outer_shadowed.to_vec();
    let mut rewriter = SpecSubst { ip, map, let_defs, seen_lets, budget, overflowed: None };
    let ok = tlx_sema::visit::try_rewrite_locals(e, &mut shadowed, 0, &mut rewriter);
    if let Some(err) = rewriter.overflowed {
        return Err(err);
    }
    Ok(ok)
}
