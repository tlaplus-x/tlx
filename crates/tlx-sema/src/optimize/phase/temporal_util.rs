//! Shared temporal HIR helpers and lowered state-atom representation reused
//! across temporal symmetry (`temporal_sym`), temporal erasure (`erasure::temporal`),
//! and future temporal state-projection passes (`CODE-08`).

use crate::builtins::Builtin as B;
use crate::hir::*;

use super::const_eval::is_pure_state_builtin;
use super::equiv_sym::{ir::FormId, lower::LowerCtx};

/// Unwrap a top-level `ENABLED(action)` builtin application.
pub(in crate::optimize::phase) fn unwrap_enabled(e: &Expr) -> Option<&Expr> {
    match &*e.kind {
        ExprKind::Builtin { op: B::Enabled, args } if args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

/// Split `<<A>>_sub` into `(A, Some(sub))`, or return `(e, None)` for a plain action.
pub(in crate::optimize::phase) fn split_angle_step(e: &Expr) -> (&Expr, Option<&Expr>) {
    match &*e.kind {
        ExprKind::AngleAction { action, sub } => (action, Some(sub)),
        _ => (e, None),
    }
}

/// Match `action` against `next_norm` on non-stuttering steps under `sub`:
/// returns `None` if `<<action>>_sub` and `<<next_norm>>_sub` are not proved
/// equivalent on non-stuttering steps; otherwise returns `Some(dropped)` where
/// `dropped` lists every action-side stuttering branch discarded from `action`
/// (empty when `action` is alpha-equivalent to `next_norm` or adds no
/// stuttering branches).
///
/// Callers MUST verify every branch in `dropped` against their projection's
/// observation and strict totality checks (including its bounds), because TLX
/// still evaluates the original `action` on changing steps and in `ENABLED`.
pub(in crate::optimize::phase) fn action_equiv_next_under_sub(
    action: &Expr,
    next_norm: &Expr,
    next_branches: &[super::Branch],
    sub: &Expr,
) -> Option<Vec<Expr>> {
    if super::expr_alpha_eq(action, next_norm) {
        return Some(Vec::new());
    }
    if push_prime_to_vars(sub).is_none() || contains_empty_or(action) {
        return None;
    }
    let mut sub_vars = std::collections::BTreeSet::new();
    super::collect_phase_vars(sub, false, &mut sub_vars);
    if sub_vars.is_empty() {
        return None;
    }
    let act_branches = super::branches_with_hooks(action, &ActionEquivSplitHooks)?;
    let fallback_span = next_norm.span;
    let mut act_live = Vec::new();
    let mut act_stutter = Vec::new();
    for b in &act_branches {
        let e = branch_to_expr(b, fallback_span);
        if branch_stutters_on_vars(b, &sub_vars) {
            act_stutter.push(e);
        } else {
            act_live.push(e);
        }
    }
    let next_live: Vec<Expr> =
        next_branches.iter().filter(|b| !branch_stutters_on_vars(b, &sub_vars)).map(|b| branch_to_expr(b, fallback_span)).collect();
    if act_live.is_empty() || next_live.is_empty() {
        return None;
    }
    let equiv = act_live.iter().all(|a| next_live.iter().any(|n| super::expr_alpha_eq(a, n)))
        && next_live.iter().all(|n| act_live.iter().any(|a| super::expr_alpha_eq(a, n)));
    equiv.then_some(act_stutter)
}

struct ActionEquivSplitHooks;

impl super::BranchSplitHooks for ActionEquivSplitHooks {
    fn split_if(&self) -> bool {
        true
    }

    fn allow_empty_and_factor(&self, _prior: &super::Branch) -> bool {
        false
    }

    fn allow_and_join(&self, prior: &super::Branch, next: &super::Branch) -> bool {
        for b1 in &prior.bounds {
            for id in b1.vars.locals() {
                if next.bounds.iter().any(|b2| b2.vars.locals().contains(id)) {
                    return false;
                }
            }
        }
        true
    }

    fn allow_if_split(&self, _cond: &Expr, then_empty: bool, els_empty: bool, _then_has_bounds: bool, _els_has_bounds: bool) -> bool {
        !then_empty && !els_empty
    }
}

fn contains_empty_or(e: &Expr) -> bool {
    if matches!(&*e.kind, ExprKind::Or(es) if es.is_empty()) {
        return true;
    }
    let mut found = false;
    crate::visit::children(e, &mut |c| found |= contains_empty_or(c));
    found
}

fn branch_stutters_on_vars(branch: &super::Branch, sub_vars: &std::collections::BTreeSet<VarId>) -> bool {
    sub_vars.iter().all(|&v| {
        branch.terms.iter().any(|t| {
            let u = super::unwrap_tlc_eval(t);
            if super::hir_util::is_ordinary_unchanged_of(u, v) {
                return true;
            }
            matches!(
                &*u.kind,
                ExprKind::Builtin { op: B::Eq, args }
                    if args.len() == 2
                        && ((super::variable(&args[0], true) == Some(v) && super::variable(&args[1], false) == Some(v))
                            || (super::variable(&args[1], true) == Some(v) && super::variable(&args[0], false) == Some(v)))
            )
        })
    })
}

fn branch_to_expr(b: &super::Branch, fallback_span: Span) -> Expr {
    let span = b.terms.first().map(|t| t.span).or_else(|| b.bounds.first().map(|x| x.set.span)).unwrap_or(fallback_span);
    let body = match b.terms.as_slice() {
        [] => Expr::new(ExprKind::Bool(true), span),
        [one] => one.clone(),
        many => Expr::new(ExprKind::And(many.to_vec()), span),
    };
    if b.bounds.is_empty() {
        body
    } else {
        Expr::new(ExprKind::Quant { kind: tlx_front::ast::QuantKind::Exists, bounds: b.bounds.clone(), body }, span)
    }
}

/// Lowered temporal state atom backed by shared `RuleIr` [`FormId`]s so sort
/// checking and Lean rendering consume one representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum LoweredStateAtom {
    Pred(FormId),
    Enabled(FormId),
}

impl LoweredStateAtom {
    pub(in crate::optimize::phase) fn form_id(self) -> FormId {
        match self {
            Self::Pred(id) | Self::Enabled(id) => id,
        }
    }

    pub(in crate::optimize::phase) fn render_lean(self, ctx: &mut LowerCtx<'_>) -> Option<String> {
        match self {
            Self::Pred(id) => Some(format!("(StateAtomForm.pred {})", ctx.render_form_committed(id)?)),
            Self::Enabled(id) => Some(format!("(StateAtomForm.enabled {})", ctx.render_form_committed(id)?)),
        }
    }
}

/// Push a single outer TLA+ prime (`'`) down to every state-variable leaf
/// `Var(v) -> Prime(Var(v))` inside a pure normalized state-level expression.
///
/// Fails closed (`None`) on nested `Prime`, `Enabled`, `Unchanged`, temporal or
/// action modalities, non-pure or volatile builtins, unexpanded `Apply`/`Let`/`OpArg`,
/// `InstVar`, unbounded quantifiers/`CHOOSE`, bare `@` outside an `EXCEPT` RHS,
/// or depth/node budget exhaustion (`CODE-15`, `CODE-18`).
pub(in crate::optimize::phase) fn push_prime_to_vars(e: &Expr) -> Option<Expr> {
    prime_push::run(e)
}

mod prime_push {
    use super::*;

    const MAX_PRIME_PUSH_DEPTH: usize = 64;
    const MAX_PRIME_PUSH_NODES: usize = 4096;

    pub(super) fn run(e: &Expr) -> Option<Expr> {
        let mut nodes = 0usize;
        push_prime_rec(e, false, 0, &mut nodes)
    }

    fn push_prime_bounds(bounds: &[Bound], in_except_rhs: bool, depth: usize, nodes: &mut usize) -> Option<Vec<Bound>> {
        bounds
            .iter()
            .map(|b| {
                let set = push_prime_rec(&b.set, in_except_rhs, depth, nodes)?;
                Some(Bound { vars: b.vars.clone(), set })
            })
            .collect()
    }

    fn push_prime_list(es: &[Expr], in_except_rhs: bool, depth: usize, nodes: &mut usize) -> Option<Vec<Expr>> {
        es.iter().map(|x| push_prime_rec(x, in_except_rhs, depth, nodes)).collect()
    }

    fn push_prime_rec(e: &Expr, in_except_rhs: bool, depth: usize, nodes: &mut usize) -> Option<Expr> {
        if depth > MAX_PRIME_PUSH_DEPTH {
            return None;
        }
        *nodes += 1;
        if *nodes > MAX_PRIME_PUSH_NODES {
            return None;
        }
        let next = depth + 1;
        let span = e.span;
        let kind = match &*e.kind {
            ExprKind::Num(_)
            | ExprKind::BigNum(_)
            | ExprKind::Decimal(_)
            | ExprKind::Str(_)
            | ExprKind::Bool(_)
            | ExprKind::CfgLiteral(_)
            | ExprKind::Const(_)
            | ExprKind::Local(_) => return Some(e.clone()),
            ExprKind::At => {
                if !in_except_rhs {
                    return None;
                }
                return Some(e.clone());
            }
            ExprKind::Var(v) => ExprKind::Builtin { op: B::Prime, args: vec![Expr::new(ExprKind::Var(*v), span)] },
            ExprKind::InstVar { .. }
            | ExprKind::Apply { .. }
            | ExprKind::OpArg(_)
            | ExprKind::Let { .. }
            | ExprKind::QuantUnbounded { .. }
            | ExprKind::TemporalQuant { .. }
            | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. } => return None,
            ExprKind::Lambda { params, body } => {
                ExprKind::Lambda { params: params.clone(), body: push_prime_rec(body, in_except_rhs, next, nodes)? }
            }
            ExprKind::And(es) => ExprKind::And(push_prime_list(es, in_except_rhs, next, nodes)?),
            ExprKind::Or(es) => ExprKind::Or(push_prime_list(es, in_except_rhs, next, nodes)?),
            ExprKind::SetEnum(es) => ExprKind::SetEnum(push_prime_list(es, in_except_rhs, next, nodes)?),
            ExprKind::Tuple(es) => ExprKind::Tuple(push_prime_list(es, in_except_rhs, next, nodes)?),
            ExprKind::Quant { kind, bounds, body } => ExprKind::Quant {
                kind: *kind,
                bounds: push_prime_bounds(bounds, in_except_rhs, next, nodes)?,
                body: push_prime_rec(body, in_except_rhs, next, nodes)?,
            },
            ExprKind::Choose { vars, set, body } => {
                let set = set.as_ref()?;
                ExprKind::Choose {
                    vars: vars.clone(),
                    set: Some(push_prime_rec(set, in_except_rhs, next, nodes)?),
                    body: push_prime_rec(body, in_except_rhs, next, nodes)?,
                }
            }
            ExprKind::If { cond, then, els } => ExprKind::If {
                cond: push_prime_rec(cond, in_except_rhs, next, nodes)?,
                then: push_prime_rec(then, in_except_rhs, next, nodes)?,
                els: push_prime_rec(els, in_except_rhs, next, nodes)?,
            },
            ExprKind::Case { arms, other } => {
                let primed_arms = arms
                    .iter()
                    .map(|(c, b)| Some((push_prime_rec(c, in_except_rhs, next, nodes)?, push_prime_rec(b, in_except_rhs, next, nodes)?)))
                    .collect::<Option<Vec<_>>>()?;
                let primed_other = match other {
                    Some(o) => Some(push_prime_rec(o, in_except_rhs, next, nodes)?),
                    None => None,
                };
                ExprKind::Case { arms: primed_arms, other: primed_other }
            }
            ExprKind::SetFilter { bound, pred } => ExprKind::SetFilter {
                bound: Bound { vars: bound.vars.clone(), set: push_prime_rec(&bound.set, in_except_rhs, next, nodes)? },
                pred: push_prime_rec(pred, in_except_rhs, next, nodes)?,
            },
            ExprKind::SetMap { expr, bounds } => ExprKind::SetMap {
                expr: push_prime_rec(expr, in_except_rhs, next, nodes)?,
                bounds: push_prime_bounds(bounds, in_except_rhs, next, nodes)?,
            },
            ExprKind::FnConstruct { bounds, body } => ExprKind::FnConstruct {
                bounds: push_prime_bounds(bounds, in_except_rhs, next, nodes)?,
                body: push_prime_rec(body, in_except_rhs, next, nodes)?,
            },
            ExprKind::FnApp { func, args } => ExprKind::FnApp {
                func: push_prime_rec(func, in_except_rhs, next, nodes)?,
                args: push_prime_list(args, in_except_rhs, next, nodes)?,
            },
            ExprKind::FnSet { domain, range } => ExprKind::FnSet {
                domain: push_prime_rec(domain, in_except_rhs, next, nodes)?,
                range: push_prime_rec(range, in_except_rhs, next, nodes)?,
            },
            ExprKind::Record(fs) => {
                let primed = fs
                    .iter()
                    .map(|(k, v)| Some((k.clone(), push_prime_rec(v, in_except_rhs, next, nodes)?)))
                    .collect::<Option<Vec<_>>>()?;
                ExprKind::Record(primed)
            }
            ExprKind::RecordSet(fs) => {
                let primed = fs
                    .iter()
                    .map(|(k, v)| Some((k.clone(), push_prime_rec(v, in_except_rhs, next, nodes)?)))
                    .collect::<Option<Vec<_>>>()?;
                ExprKind::RecordSet(primed)
            }
            ExprKind::Field { record, field } => {
                ExprKind::Field { record: push_prime_rec(record, in_except_rhs, next, nodes)?, field: field.clone() }
            }
            ExprKind::Except { base, updates } => {
                let primed_base = push_prime_rec(base, in_except_rhs, next, nodes)?;
                let mut primed_updates = Vec::with_capacity(updates.len());
                for (path, val) in updates {
                    let mut primed_path = Vec::with_capacity(path.len());
                    for key in path {
                        match key {
                            ExceptKey::Field(f) => primed_path.push(ExceptKey::Field(f.clone())),
                            ExceptKey::Index(ixs) => {
                                primed_path.push(ExceptKey::Index(push_prime_list(ixs, in_except_rhs, next, nodes)?));
                            }
                        }
                    }
                    let primed_val = push_prime_rec(val, true, next, nodes)?;
                    primed_updates.push((primed_path, primed_val));
                }
                ExprKind::Except { base: primed_base, updates: primed_updates }
            }
            ExprKind::Builtin { op, args } => {
                if !is_pure_state_builtin(*op) {
                    return None;
                }
                ExprKind::Builtin { op: *op, args: push_prime_list(args, in_except_rhs, next, nodes)? }
            }
        };
        Some(Expr::new(kind, span))
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_front::ast::{FairnessKind, QuantKind};

    use super::super::expr_alpha_eq;
    use super::*;

    fn mk(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::default())
    }

    fn var(id: u32) -> Expr {
        mk(ExprKind::Var(VarId(id)))
    }

    fn primed_var(id: u32) -> Expr {
        mk(ExprKind::Builtin { op: B::Prime, args: vec![var(id)] })
    }

    fn local(id: u32) -> Expr {
        mk(ExprKind::Local(LocalId(id)))
    }

    fn num(n: i128) -> Expr {
        mk(ExprKind::Num(n))
    }

    #[test]
    fn unwrap_enabled_and_split_angle_step_cover_positive_and_negative_shapes() {
        let act = var(0);
        let en = mk(ExprKind::Builtin { op: B::Enabled, args: vec![act.clone()] });
        assert!(expr_alpha_eq(unwrap_enabled(&en).unwrap(), &act));
        assert!(unwrap_enabled(&act).is_none());
        let bad_arity = mk(ExprKind::Builtin { op: B::Enabled, args: vec![act.clone(), var(1)] });
        assert!(unwrap_enabled(&bad_arity).is_none());

        let sub = mk(ExprKind::Tuple(vec![var(0), var(1)]));
        let angle = mk(ExprKind::AngleAction { action: act.clone(), sub: sub.clone() });
        let (a, s) = split_angle_step(&angle);
        assert!(expr_alpha_eq(a, &act));
        assert!(expr_alpha_eq(s.unwrap(), &sub));
        let (a2, s2) = split_angle_step(&act);
        assert!(expr_alpha_eq(a2, &act));
        assert!(s2.is_none());
    }

    #[test]
    fn action_equiv_next_under_sub_reports_dropped_action_side_stutters() {
        let sub = mk(ExprKind::Tuple(vec![var(0), var(1)]));
        let work = mk(ExprKind::And(vec![
            mk(ExprKind::Builtin { op: B::Eq, args: vec![primed_var(0), num(1)] }),
            mk(ExprKind::Builtin { op: B::Unchanged, args: vec![var(1)] }),
        ]));
        let stutter = mk(ExprKind::Builtin { op: B::Unchanged, args: vec![sub.clone()] });
        let next_with_stutter = mk(ExprKind::Or(vec![work.clone(), stutter.clone()]));
        let next_branches = super::super::branches_with_if(&next_with_stutter).unwrap();

        // Next adds plain UNCHANGED vars (MiniC1cs shape): zero action-side branches dropped.
        let dropped = action_equiv_next_under_sub(&work, &next_with_stutter, &next_branches, &sub).unwrap();
        assert!(dropped.is_empty());

        // Action adds a guarded stuttering disjunct: must be returned in `dropped` with its bounds.
        let idle = mk(ExprKind::And(vec![
            mk(ExprKind::Quant {
                kind: QuantKind::Exists,
                bounds: vec![Bound { vars: BoundVars::Many(vec![LocalId(7)]), set: var(0) }],
                body: mk(ExprKind::Builtin { op: B::Eq, args: vec![local(7), num(1)] }),
            }),
            stutter.clone(),
        ]));
        let work_branches = super::super::branches_with_if(&work).unwrap();
        let act_with_idle = mk(ExprKind::Or(vec![idle, work.clone()]));
        let dropped_idle = action_equiv_next_under_sub(&act_with_idle, &work, &work_branches, &sub).unwrap();
        assert_eq!(dropped_idle.len(), 1);
        assert!(matches!(&*dropped_idle[0].kind, ExprKind::Quant { kind: QuantKind::Exists, bounds, .. } if bounds.len() == 1));

        // Action containing an empty Or fails closed rather than silently dropping terms.
        let bad_empty_or = mk(ExprKind::Or(vec![mk(ExprKind::And(vec![var(0), mk(ExprKind::Or(vec![]))])), work.clone()]));
        assert!(action_equiv_next_under_sub(&bad_empty_or, &work, &work_branches, &sub).is_none());
    }

    #[test]
    fn push_prime_to_vars_primes_only_state_variables_across_pure_forms() {
        let expr = mk(ExprKind::Tuple(vec![
            var(0),
            local(3),
            num(7),
            mk(ExprKind::Const(ConstId(1))),
            mk(ExprKind::Record(vec![(
                Arc::from("f"),
                mk(ExprKind::FnApp { func: var(1), args: vec![mk(ExprKind::Builtin { op: B::Plus, args: vec![var(2), local(3)] })] }),
            )])),
            mk(ExprKind::Except {
                base: var(1),
                updates: vec![(
                    vec![ExceptKey::Index(vec![var(0)])],
                    mk(ExprKind::Builtin { op: B::Plus, args: vec![mk(ExprKind::At), var(2)] }),
                )],
            }),
            mk(ExprKind::Quant {
                kind: QuantKind::Forall,
                bounds: vec![Bound { vars: BoundVars::Many(vec![LocalId(4)]), set: var(3) }],
                body: mk(ExprKind::Builtin { op: B::Eq, args: vec![local(4), var(0)] }),
            }),
            mk(ExprKind::Case { arms: vec![(mk(ExprKind::Bool(true)), var(0))], other: Some(var(1)) }),
        ]));

        let expected = mk(ExprKind::Tuple(vec![
            primed_var(0),
            local(3),
            num(7),
            mk(ExprKind::Const(ConstId(1))),
            mk(ExprKind::Record(vec![(
                Arc::from("f"),
                mk(ExprKind::FnApp {
                    func: primed_var(1),
                    args: vec![mk(ExprKind::Builtin { op: B::Plus, args: vec![primed_var(2), local(3)] })],
                }),
            )])),
            mk(ExprKind::Except {
                base: primed_var(1),
                updates: vec![(
                    vec![ExceptKey::Index(vec![primed_var(0)])],
                    mk(ExprKind::Builtin { op: B::Plus, args: vec![mk(ExprKind::At), primed_var(2)] }),
                )],
            }),
            mk(ExprKind::Quant {
                kind: QuantKind::Forall,
                bounds: vec![Bound { vars: BoundVars::Many(vec![LocalId(4)]), set: primed_var(3) }],
                body: mk(ExprKind::Builtin { op: B::Eq, args: vec![local(4), primed_var(0)] }),
            }),
            mk(ExprKind::Case { arms: vec![(mk(ExprKind::Bool(true)), primed_var(0))], other: Some(primed_var(1)) }),
        ]));

        let primed = push_prime_to_vars(&expr).expect("pure state expression must prime cleanly");
        assert!(expr_alpha_eq(&primed, &expected));
    }

    #[test]
    fn push_prime_to_vars_fails_closed_on_impure_action_temporal_and_budget_caps() {
        let bad = vec![
            primed_var(0),
            mk(ExprKind::Builtin { op: B::Enabled, args: vec![var(0)] }),
            mk(ExprKind::Builtin { op: B::Unchanged, args: vec![var(0)] }),
            mk(ExprKind::Builtin { op: B::Always, args: vec![var(0)] }),
            mk(ExprKind::Builtin { op: B::WhilePlus, args: vec![var(0), var(1)] }),
            mk(ExprKind::Builtin { op: B::TLCGet, args: vec![mk(ExprKind::Str(Arc::from("level")))] }),
            mk(ExprKind::Builtin { op: B::PrintT, args: vec![var(0)] }),
            mk(ExprKind::Builtin { op: B::IOEnv, args: vec![] }),
            mk(ExprKind::Builtin { op: B::UnsupportedCounterExample, args: vec![] }),
            mk(ExprKind::AngleAction { action: var(0), sub: var(1) }),
            mk(ExprKind::BoxAction { action: var(0), sub: var(1) }),
            mk(ExprKind::Fairness { kind: FairnessKind::Strong, sub: var(0), action: var(1), enabled: None }),
            mk(ExprKind::Apply { op: OpRef::Def(DefId(0)), args: vec![var(0)] }),
            mk(ExprKind::Let { defs: vec![], body: var(0) }),
            mk(ExprKind::OpArg(OpRef::Param(LocalId(0)))),
            mk(ExprKind::InstVar { slot: 0, subst: var(0) }),
            mk(ExprKind::QuantUnbounded { kind: QuantKind::Exists, vars: vec![LocalId(0)], body: var(0) }),
            mk(ExprKind::TemporalQuant { kind: QuantKind::Exists, vars: vec![LocalId(0)], body: var(0) }),
            mk(ExprKind::Choose { vars: BoundVars::Many(vec![LocalId(0)]), set: None, body: var(0) }),
            mk(ExprKind::At),
            mk(ExprKind::Except { base: var(0), updates: vec![(vec![ExceptKey::Index(vec![mk(ExprKind::At)])], num(1))] }),
        ];
        for e in &bad {
            assert!(push_prime_to_vars(e).is_none(), "expected fail-closed None for {e:?}");
        }

        // Depth cap (> 64 nested nodes).
        let mut deep = var(0);
        for _ in 0..70 {
            deep = mk(ExprKind::Tuple(vec![deep]));
        }
        assert!(push_prime_to_vars(&deep).is_none());

        // Node budget cap (> 4096 nodes at shallow depth).
        let wide = mk(ExprKind::Tuple(vec![var(0); 4100]));
        assert!(push_prime_to_vars(&wide).is_none());
    }

    fn run_lean_if_available(tag: &str, body: &str) -> Option<String> {
        let dir = tlx_testkit::TempDir::new(tag);
        let file = dir.write("Test.lean", body);
        let out = std::process::Command::new("lean").args(["-t0", "-DwarningAsError=true"]).arg(&file).output();
        match out {
            Ok(o) => {
                let stdout = String::from_utf8_lossy(&o.stdout).into_owned();
                let stderr = String::from_utf8_lossy(&o.stderr).into_owned();
                assert!(o.status.success(), "lean failed for {tag}:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}");
                Some(stdout)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => panic!("failed to invoke lean for {tag}: {e}"),
        }
    }

    fn assert_only_standard_lean_axioms(stdout: &str, theorems: &[&str]) {
        const ALLOWED: &[&str] = &["propext", "Classical.choice", "Quot.sound"];
        for thm in theorems {
            let needle = format!("'{thm}'");
            let pos = stdout.find(&needle).unwrap_or_else(|| panic!("missing `#print axioms` output for {thm}:\n{stdout}"));
            let rest = &stdout[pos..];
            if let Some(after_open) = rest.strip_prefix(&format!("'{thm}' depends on axioms: [")) {
                let close = after_open.find(']').unwrap_or_else(|| panic!("unterminated `#print axioms` list for {thm}:\n{rest}"));
                let inner = &after_open[..close];
                assert!(!inner.contains("sorryAx"), "sorryAx found in {thm}: [{inner}]");
                for ax in inner.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    assert!(ALLOWED.contains(&ax), "unexpected axiom `{ax}` in {thm}: [{inner}]");
                }
            } else {
                assert!(
                    rest.starts_with(&format!("'{thm}' does not depend on any axioms")),
                    "unrecognized `#print axioms` format for {thm}:\n{rest}"
                );
            }
        }
    }

    #[test]
    fn temporal_projection_is_standalone_and_temporal_sym_bridge_typechecks_in_lean() {
        // 1. Standalone check: `TemporalProjection.lean` compiles with ONLY `Rules.lean` + `TemporalLogic.lean`
        // (zero dependency on `EquivSymCertificate.lean` or `OrbitQuotient.lean`).
        let standalone = format!(
            "{}\n{}\n{}\n",
            include_str!("../Rules.lean"),
            include_str!("../TemporalLogic.lean"),
            include_str!("../TemporalProjection.lean"),
        );
        let _ = run_lean_if_available("temporal-proj-standalone", &standalone);

        // 2. Concrete two-stage composition test:
        //    Stage 1: `S = (Fin 2 → Bool) × Bool × Bool` -> `A = Fin 2 → Bool`
        //             with hidden bit `s.2.1` and non-trivial inductive invariant `valid s := s.2.2 = true`.
        //    Stage 2: `Sym(2)` permutation group acting on `A = Fin 2 → Bool` via `OrbitQuotient`
        //             and `TemporalSymRule.TemporalSystem` (covering both `graphStep` SF and `statePred` WF).
        let instance = r#"
namespace SyntheticTwoStageTest
open TlxOptimization EquivRule TemporalSymRule TemporalProjectionRule

abbrev A := Fin 2 → Bool
abbrev S := A × Bool × Bool
abbrev sizes : Fin 1 → Nat := fun _ => 2
abbrev g0 : Fin 1 := ⟨0, by decide⟩

def toggle (i : Fin 2) (a : A) : A :=
  fun j => if j = i then !(a j) else a j

def redSys : ConstrainedSystem A where
  initial a := ∀ i, a i = false
  next a b := ∃ i : Fin 2, b = toggle i a
  safe _ := True
  initSafe _ := True
  constraint _ := True
  actionConstraint _ _ := True
  actionSafe _ _ := True

def concSys : ConstrainedSystem S where
  initial s := (∀ i, s.1 i = false) ∧ s.2.2 = true
  next s t := (∃ i : Fin 2, t.1 = toggle i s.1) ∧ t.2.2 = s.2.2
  safe _ := True
  initSafe _ := True
  constraint _ := True
  actionConstraint _ _ := True
  actionSafe _ _ := True

def renameA (p : GroupPerm sizes) (a : A) : A :=
  fun i => a ((p g0).invFun i)

theorem renameA_toggle (p : GroupPerm sizes) (i : Fin 2) (a : A) :
    renameA p (toggle i a) = toggle ((p g0).toFun i) (renameA p a) := by
  funext j
  simp only [renameA, toggle]
  by_cases h : (p g0).invFun j = i
  · have hj : j = (p g0).toFun i := by
      rw [← h, (p g0).right]
    simp only [hj, (p g0).left, ↓reduceIte]
  · have hj : j ≠ (p g0).toFun i := by
      intro heq
      apply h
      rw [heq, (p g0).left]
    simp only [h, hj, ↓reduceIte]

theorem renameA_inj (p : GroupPerm sizes) {a b : A} (h : renameA p a = renameA p b) : a = b := by
  funext i
  have h1 := congrFun h ((p g0).toFun i)
  simpa only [renameA, (p g0).left] using h1

def oq : OrbitQuotient sizes A where
  system := redSys
  rename := renameA
  rename_identity _ := rfl
  rename_then _ _ _ := rfl
  rename_inverse p a := by
    funext i
    simp only [renameA, GroupPerm.inverse, Permutation.inverse, (p g0).left]
  next_rename p _ a b h := by
    rcases h with ⟨i, rfl⟩
    exact ⟨(p g0).toFun i, renameA_toggle p i a⟩
  safe_rename _ _ _ := Iff.rfl
  initSafe_rename _ _ _ := Iff.rfl
  constraint_rename _ _ _ := Iff.rfl
  actionConstraint_rename _ _ _ _ := Iff.rfl
  actionSafe_rename _ _ _ _ := Iff.rfl

def ts : TemporalSystem sizes A where
  oq := oq
  numStateAtoms := 1
  numActionAtoms := 1
  numFair := 2
  stateAtom _ a := ∃ i : Fin 2, a i = true
  actionAtom _ a b := a ≠ b
  fairTaken _ a b := a ≠ b
  fairStrong k := decide (k.val = 0)
  fairEnabledSpec k :=
    if k.val = 0 then .graphStep else .statePred (fun a => ∃ i : Fin 2, a i = false)
  stateAtom_rename p _ _ a := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨(p g0).invFun i, hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨(p g0).toFun i, ?_⟩
      simpa only [oq, renameA, (p g0).left] using hi
  actionAtom_rename p _ _ a b := by
    constructor
    · intro h heq; exact h (congrArg (renameA p) heq)
    · intro h heq; exact h (renameA_inj p heq)
  fairTaken_rename p _ _ a b := by
    constructor
    · intro h heq; exact h (congrArg (renameA p) heq)
    · intro h heq; exact h (renameA_inj p heq)
  fairEnabledSpec_rename p _ k := by
    by_cases hk : k.val = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      intro a
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨(p g0).invFun i, hi⟩
      · rintro ⟨i, hi⟩
        refine ⟨(p g0).toFun i, ?_⟩
        simpa only [oq, renameA, (p g0).left] using hi

def tp : TemporalProjection S A ts.numStateAtoms ts.numActionAtoms ts.numFair where
  concrete := concSys
  reduced := redSys
  project s := s.1
  valid s := s.2.2 = true
  initialValid _ h := h.2
  closed _ _ hv hnext := hnext.2.trans hv
  initial a := by
    constructor
    · intro h; exact ⟨(a, false, true), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨s, ⟨h, _⟩, rfl⟩; exact h
  forward _ _ _ hnext := hnext.1
  backward s a hv hnext := ⟨(a, !s.2.1, true), ⟨hnext, hv.symm⟩, rfl⟩
  constraint_iff _ _ := Iff.rfl
  actionConstraint_iff _ _ _ _ := Iff.rfl
  concreteStateAtom _ s := s.2.2 = true ∧ ∃ i : Fin 2, s.1 i = true
  reducedStateAtom _ a := ∃ i : Fin 2, a i = true
  stateAtom_iff _ _ hv := ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  concreteActionAtom _ s t := s.1 ≠ t.1
  reducedActionAtom _ a b := a ≠ b
  actionAtom_iff _ _ _ _ _ := Iff.rfl
  fairStrong k := decide (k.val = 0)
  fairEnabledIsGraph k := decide (k.val = 0)
  concreteFairTaken _ s t := s.1 ≠ t.1
  reducedFairTaken _ a b := a ≠ b
  concreteFairRawEnabled _ s := s.2.2 = true ∧ ∃ i : Fin 2, s.1 i = false
  reducedFairRawEnabled _ a := ∃ i : Fin 2, a i = false
  fairTaken_iff_of_step _ _ _ _ _ := Iff.rfl
  fairRawEnabled_iff _ _ hv := ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩

def br : TemporalSymBridge (S := S) ts where
  tp := tp
  initial_iff _ := Iff.rfl
  next_iff _ _ := Iff.rfl
  constraint_iff _ := Iff.rfl
  actionConstraint_iff _ _ := Iff.rfl
  stateAtom_iff _ _ := Iff.rfl
  actionAtom_iff _ _ _ := Iff.rfl
  fairStrong_eq _ := rfl
  fairTaken_iff _ _ _ := Iff.rfl
  fairEnabled_iff k a := by
    by_cases hk : k.val = 0
    · simp only [TemporalProjection.reducedFairEnabled, TemporalSystem.fairEnabled, tp, ts, hk, ↓reduceIte]
      constructor
      · rintro ⟨b, hstep, htk⟩
        exact ⟨b, hstep.elim Or.inl (fun h => Or.inr h.symm), htk⟩
      · rintro ⟨b, hstep, htk⟩
        exact ⟨b, hstep.elim Or.inl (fun h => Or.inr h.symm), htk⟩
    · simp [TemporalProjection.reducedFairEnabled, TemporalSystem.fairEnabled, tp, ts, hk]

theorem synthetic_trace_projects (σ : Nat → S) (hσ : br.tp.ConcreteFairTrace σ) :
    let τ : Nat → QState ts.oq := fun n => br.project (σ n)
    let lbl : Nat → StepLabel ts.numActionAtoms ts.numFair :=
      fun n => ts.concreteLabel (br.tp.project (σ n)) (br.tp.project (σ (n + 1)))
    ts.QuotientFairTrace τ lbl ∧
      ∀ φ n, br.tp.evalConcreteLtl φ σ n ↔ ts.evalQuotientLtl φ τ lbl n :=
  br.trace_projects σ hσ

theorem synthetic_quotient_trace_lifts (τ : Nat → QState ts.oq)
    (lbl : Nat → StepLabel ts.numActionAtoms ts.numFair)
    (hτ : ts.QuotientFairTrace τ lbl) :
    ∃ σ : Nat → S,
      br.tp.ConcreteFairTrace σ ∧
      (∀ n, br.project (σ n) = τ n) ∧
      (∀ n, ts.stepMatchesLabel (br.tp.project (σ n)) (br.tp.project (σ (n + 1))) (lbl n)) ∧
      (∀ φ n, br.tp.evalConcreteLtl φ σ n ↔ ts.evalQuotientLtl φ τ lbl n) :=
  br.quotient_trace_lifts τ lbl hτ

theorem synthetic_compose_temporal_symmetry (φ : LtlFormula ts.numStateAtoms ts.numActionAtoms) :
    (∀ σ, br.tp.ConcreteFairTrace σ → br.tp.evalConcreteLtl φ σ 0) ↔
    (∀ τ lbl, ts.QuotientFairTrace τ lbl → ts.evalQuotientLtl φ τ lbl 0) :=
  br.compose_temporal_symmetry φ

theorem synthetic_stage1_lasso_lifts (rl : ReducedLasso A) (hfair : br.tp.ReducedFairTrace rl.trace) :
    ∃ cl : ConcreteLasso S,
      br.tp.ConcreteFairTrace cl.trace ∧
      (∀ n, br.tp.project (cl.trace n) = rl.trace n) ∧
      (∀ φ, br.tp.evalConcreteLtl φ cl.trace 0 ↔ br.tp.evalReducedLtl φ rl.trace 0) := by
  let mkS : A → S := fun a => (a, false, true)
  obtain ⟨cl, _, _, hcl_fair, hcl_proj, hcl_eval⟩ :=
    br.tp.reduced_lasso_lifts_of_two_round_closure rl hfair (fun n => mkS (rl.trace n))
      ⟨⟨hfair.1.1, rfl⟩, trivial⟩
      (fun n => by
        rcases hfair.2.1 n with ⟨hnext, _, _⟩ | heq
        · exact Or.inl ⟨⟨hnext, rfl⟩, trivial, trivial⟩
        · exact Or.inr (congrArg mkS heq))
      (fun _ => rfl)
      (by
        have hper2 := rl.trace_periodic (rl.pref.length + rl.cyc.length) (Nat.le_add_right _ _)
        exact congrArg mkS hper2)
  exact ⟨cl, hcl_fair, hcl_proj, hcl_eval⟩

theorem synthetic_compose_quotient_lasso_lifts
    (lasso : QuotientLasso ts)
    (hfair : ts.QuotientFairTrace lasso.trace lasso.labels)
    (orbit_cover : List A)
    (hcover : ∀ a', ts.oq.symProject a' = lasso.cycleEntry → a' ∈ orbit_cover) :
    ∃ cl : ConcreteLasso S,
      br.tp.ConcreteFairTrace cl.trace ∧
      (∀ n, br.project (cl.trace n) = lasso.trace n) ∧
      (∀ φ, br.tp.evalConcreteLtl φ cl.trace 0 ↔ ts.evalQuotientLtl φ lasso.trace lasso.labels 0) :=
  br.compose_quotient_lasso_lifts lasso hfair orbit_cover hcover synthetic_stage1_lasso_lifts

#print axioms synthetic_trace_projects
#print axioms synthetic_quotient_trace_lifts
#print axioms synthetic_compose_temporal_symmetry
#print axioms synthetic_compose_quotient_lasso_lifts

end SyntheticTwoStageTest
"#;

        let composed = format!(
            "{}\n{}\n{}\n{}\n{}\n{}\n{}\n{}\n",
            include_str!("../Rules.lean"),
            include_str!("../EquivSymCertificate.lean"),
            include_str!("../OrbitQuotient.lean"),
            include_str!("../TemporalLogic.lean"),
            include_str!("../TemporalSymCertificate.lean"),
            include_str!("../TemporalProjection.lean"),
            include_str!("../TemporalSymBridge.lean"),
            instance,
        );
        if let Some(stdout) = run_lean_if_available("temporal-sym-bridge", &composed) {
            assert_only_standard_lean_axioms(
                &stdout,
                &[
                    "SyntheticTwoStageTest.synthetic_trace_projects",
                    "SyntheticTwoStageTest.synthetic_quotient_trace_lifts",
                    "SyntheticTwoStageTest.synthetic_compose_temporal_symmetry",
                    "SyntheticTwoStageTest.synthetic_compose_quotient_lasso_lifts",
                ],
            );
        }
    }
}
