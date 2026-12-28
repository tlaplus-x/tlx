//! Reify `LiveSpec` atoms with non-empty constant/quantifier environments into
//! closed HIR expressions for static symmetry analysis and `TemporalSymCertificate`.

use std::sync::Arc;

use tlx_front::cfg::CfgValue;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;
use tlx_sema::optimize::{TemporalFairness, TemporalSpec};
use tlx_value::Value;

use super::liveness::{Atom, LiveSpec, StateAtom};
use crate::env::{Binding, Env, OpVal};
use crate::interp::Interp;

const MAX_REIFY_DEPTH: usize = 32;
const MAX_REIFY_NODES: usize = 4096;
const MAX_VALUE_ELEMS: usize = 256;

/// Owned closed HIR representation of a [`LiveSpec`] ready to borrow as a
/// [`TemporalSpec`] for `tlx-sema::optimize::temporal_*` certification.
pub(crate) struct ReifiedTemporal {
    pub(crate) state_atoms: Vec<Expr>,
    pub(crate) action_atoms: Vec<Expr>,
    fairness: Vec<ReifiedFair>,
}

struct ReifiedFair {
    strong: bool,
    step_idx: usize,
    enabled_pred: Option<Expr>,
}

impl ReifiedTemporal {
    /// Borrow as a [`TemporalSpec`] for `tlx-sema::optimize::temporal_*` emitters.
    pub(crate) fn as_temporal_spec<'a>(&'a self, fair_buf: &'a mut Vec<TemporalFairness<'a>>) -> TemporalSpec<'a> {
        fair_buf.clear();
        fair_buf.reserve(self.fairness.len());
        for f in &self.fairness {
            fair_buf.push(TemporalFairness {
                strong: f.strong,
                step: &self.action_atoms[f.step_idx],
                enabled_pred: f.enabled_pred.as_ref(),
            });
        }
        TemporalSpec { state_atoms: &self.state_atoms, action_atoms: &self.action_atoms, fairness: fair_buf }
    }

    /// All reified state and action atom expressions (plus any explicit
    /// fairness enabled predicates) for static `autosym::Analyzer` scanning.
    pub(crate) fn all_exprs(&self) -> impl Iterator<Item = &Expr> {
        self.state_atoms.iter().chain(self.action_atoms.iter()).chain(self.fairness.iter().filter_map(|f| f.enabled_pred.as_ref()))
    }
}

impl LiveSpec {
    /// Reify every temporal state atom, action atom, and fairness obligation
    /// into closed HIR expressions, failing closed (`None`) if any atom's
    /// environment cannot be faithfully represented in pure HIR.
    pub(crate) fn reify_temporal(&self, ip: &Interp) -> Option<ReifiedTemporal> {
        let mut action_atoms = Vec::with_capacity(self.action_atoms.len());
        for atom in self.action_atoms.iter() {
            action_atoms.push(reify_atom(ip, atom)?);
        }

        fn collect_ltl_state_atoms(ltl: &tlx_live::Ltl, out: &mut std::collections::BTreeSet<u32>) {
            match ltl {
                tlx_live::Ltl::True | tlx_live::Ltl::False | tlx_live::Ltl::Action(_) => {}
                tlx_live::Ltl::State(id) => {
                    out.insert(*id);
                }
                tlx_live::Ltl::Not(inner) | tlx_live::Ltl::Always(inner) | tlx_live::Ltl::Eventually(inner) => {
                    collect_ltl_state_atoms(inner, out);
                }
                tlx_live::Ltl::And(xs) | tlx_live::Ltl::Or(xs) => {
                    for x in xs {
                        collect_ltl_state_atoms(x, out);
                    }
                }
            }
        }
        let mut prop_state_atoms = std::collections::BTreeSet::new();
        for (_, ltl) in &self.props {
            collect_ltl_state_atoms(ltl, &mut prop_state_atoms);
        }
        for ltl in &self.alone {
            collect_ltl_state_atoms(ltl, &mut prop_state_atoms);
        }

        // Reify each state atom once so `Pred` atoms and any `EnabledVia` atoms
        // referenced by `props`/`alone` share the same closed HIR. Atoms created
        // exclusively for `SPECIFICATION` fairness (never referenced by any
        // `PROPERTY` tableau) are certified via `fairness[k].enabled_pred` or
        // `FairEnabledForm.graphStep` rather than duplicated into `state_atoms`.
        let mut reified_states: Vec<Option<Expr>> = Vec::with_capacity(self.state_atoms.len());
        let mut state_atoms = Vec::new();
        for (i, sa) in self.state_atoms.iter().enumerate() {
            let in_props = prop_state_atoms.contains(&(i as u32));
            match sa {
                StateAtom::Pred(atom) => {
                    let only_spec_fair = !in_props && self.fairness.iter().any(|f| f.enabled as usize == i);
                    if only_spec_fair {
                        reified_states.push(None);
                    } else {
                        let expr = reify_atom(ip, atom)?;
                        state_atoms.push(expr.clone());
                        reified_states.push(Some(expr));
                    }
                }
                StateAtom::EnabledVia(t, atom) => {
                    let only_spec_fair = !in_props && self.fairness.iter().any(|f| f.enabled as usize == i && f.taken == *t);
                    if only_spec_fair {
                        reified_states.push(None);
                    } else {
                        let expr = reify_atom(ip, atom)?;
                        state_atoms.push(expr.clone());
                        reified_states.push(Some(expr));
                    }
                }
            }
        }

        let mut fairness = Vec::with_capacity(self.fairness.len());
        for f in &self.fairness {
            let step_idx = f.taken as usize;
            if step_idx >= action_atoms.len() || (f.enabled as usize) >= self.state_atoms.len() {
                return None;
            }
            let enabled_pred = match &self.state_atoms[f.enabled as usize] {
                StateAtom::EnabledVia(t, _) if *t == f.taken => None,
                StateAtom::Pred(_) | StateAtom::EnabledVia(_, _) => {
                    let expr = match &reified_states[f.enabled as usize] {
                        Some(e) => e.clone(),
                        None => match &self.state_atoms[f.enabled as usize] {
                            StateAtom::Pred(a) | StateAtom::EnabledVia(_, a) => reify_atom(ip, a)?,
                        },
                    };
                    Some(expr)
                }
            };
            fairness.push(ReifiedFair { strong: f.strong, step_idx, enabled_pred });
        }

        Some(ReifiedTemporal { state_atoms, action_atoms, fairness })
    }
}

/// Reify one `Atom { expr, env }` into a closed HIR `Expr`.
pub(crate) fn reify_atom(ip: &Interp, atom: &Atom) -> Option<Expr> {
    if atom.env.is_empty() {
        return Some(atom.expr.clone());
    }
    let mut budget = MAX_REIFY_NODES;
    let mut shadowed = Vec::new();
    reify_expr(ip, &atom.expr, &atom.env, &mut shadowed, 0, &mut budget)
}

fn charge(budget: &mut usize) -> Option<()> {
    *budget = budget.checked_sub(1)?;
    Some(())
}

fn def_captures_env(ip: &Interp, d: DefId, env: &Env) -> bool {
    tlx_sema::visit::def_uses_local(&ip.prog, d, &mut |l| env.lookup(l).is_some(), &mut Vec::new())
}

fn reify_expr(ip: &Interp, e: &Expr, env: &Env, shadowed: &mut Vec<LocalId>, depth: usize, budget: &mut usize) -> Option<Expr> {
    struct EnvReifier<'a> {
        ip: &'a Interp,
        env: &'a Env,
        budget: &'a mut usize,
    }

    impl tlx_sema::visit::LocalRewriter for EnvReifier<'_> {
        fn pre(&mut self, e: &Expr, shadowed: &[LocalId], depth: usize) -> tlx_sema::visit::RewriteAction {
            use tlx_sema::visit::RewriteAction;
            if depth > MAX_REIFY_DEPTH || charge(self.budget).is_none() {
                return RewriteAction::Abort;
            }
            let span = e.span;
            match &*e.kind {
                ExprKind::Local(l) if !shadowed.contains(l) => match self.env.lookup(*l) {
                    Some(Binding::Val(v)) => {
                        value_to_hir(v, span, depth + 1, self.budget).map_or(RewriteAction::Abort, RewriteAction::Replace)
                    }
                    Some(Binding::Thunk(t)) => reify_expr(self.ip, &t.expr, &t.env, &mut Vec::new(), depth + 1, self.budget)
                        .map_or(RewriteAction::Abort, RewriteAction::Replace),
                    Some(Binding::Name(id, env2)) => {
                        reify_expr(self.ip, self.ip.prog.arena_expr(*id), env2, &mut Vec::new(), depth + 1, self.budget)
                            .map_or(RewriteAction::Abort, RewriteAction::Replace)
                    }
                    Some(Binding::Op(_) | Binding::LetCache(_)) | None => RewriteAction::Abort,
                },
                ExprKind::OpArg(OpRef::Param(l)) if !shadowed.contains(l) => match self.env.lookup(*l) {
                    Some(Binding::Op(OpVal::Ref(op))) => RewriteAction::Replace(Expr::new(ExprKind::OpArg(*op), span)),
                    _ => RewriteAction::Abort,
                },
                ExprKind::Apply { op: OpRef::Def(d), .. }
                    if !self.env.is_empty() && self.ip.prog.def_is_let(*d) && def_captures_env(self.ip, *d, self.env) =>
                {
                    RewriteAction::Abort
                }
                ExprKind::Let { defs, .. } if !self.env.is_empty() && defs.iter().any(|d| def_captures_env(self.ip, *d, self.env)) => {
                    RewriteAction::Abort
                }
                _ => RewriteAction::Keep,
            }
        }

        fn apply_param(&mut self, l: LocalId, args: &mut Vec<Expr>, span: Span, _shadowed: &[LocalId]) -> tlx_sema::visit::RewriteAction {
            use tlx_sema::visit::RewriteAction;
            match self.env.lookup(l) {
                Some(Binding::Op(OpVal::Ref(OpRef::Builtin(b)))) => {
                    RewriteAction::Replace(Expr::new(ExprKind::Builtin { op: *b, args: std::mem::take(args) }, span))
                }
                Some(Binding::Op(OpVal::Ref(op))) => {
                    RewriteAction::Replace(Expr::new(ExprKind::Apply { op: *op, args: std::mem::take(args) }, span))
                }
                _ => RewriteAction::Abort,
            }
        }
    }

    let mut out = e.clone();
    let mut rw = EnvReifier { ip, env, budget };
    tlx_sema::visit::try_rewrite_locals(&mut out, shadowed, depth, &mut rw).then_some(out)
}

fn value_to_hir(v: &Value, span: Span, depth: usize, budget: &mut usize) -> Option<Expr> {
    if depth > MAX_REIFY_DEPTH {
        return None;
    }
    charge(budget)?;
    match v {
        Value::Bool(b) => Some(Expr::new(ExprKind::Bool(*b), span)),
        Value::Int(n) => Some(Expr::new(ExprKind::Num(i128::from(i32::try_from(*n).ok()?)), span)),
        Value::Str(s) => Some(Expr::new(ExprKind::Str(Arc::from(s.as_str())), span)),
        Value::ModelValue(m) => Some(Expr::new(ExprKind::CfgLiteral(Arc::new(CfgValue::ModelValue(m.as_str().to_string()))), span)),
        Value::Interval(lo, hi) => {
            let lo32 = i32::try_from(*lo).ok()?;
            let hi32 = i32::try_from(*hi).ok()?;
            Some(Expr::new(
                ExprKind::Builtin {
                    op: B::DotDot,
                    args: vec![Expr::new(ExprKind::Num(i128::from(lo32)), span), Expr::new(ExprKind::Num(i128::from(hi32)), span)],
                },
                span,
            ))
        }
        Value::Set(es) if es.len() <= MAX_VALUE_ELEMS => {
            let items: Vec<Expr> = es.iter().map(|x| value_to_hir(x, span, depth + 1, budget)).collect::<Option<_>>()?;
            Some(Expr::new(ExprKind::SetEnum(items), span))
        }
        Value::Tuple(es) if es.len() <= MAX_VALUE_ELEMS => {
            let items: Vec<Expr> = es.iter().map(|x| value_to_hir(x, span, depth + 1, budget)).collect::<Option<_>>()?;
            Some(Expr::new(ExprKind::Tuple(items), span))
        }
        Value::Record(fs) if fs.len() <= MAX_VALUE_ELEMS => {
            let fields: Vec<(Arc<str>, Expr)> = fs
                .iter()
                .map(|(k, val)| Some((Arc::from(k.as_str()), value_to_hir(val, span, depth + 1, budget)?)))
                .collect::<Option<_>>()?;
            Some(Expr::new(ExprKind::Record(fields), span))
        }
        _ => None,
    }
}
