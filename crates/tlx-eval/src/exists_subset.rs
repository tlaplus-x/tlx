//! Narrowing of an action existential binder over a powerset
//! (`\E E \in SUBSET B : body`): the body's leading pure conjuncts that
//! constrain `E` are compiled into a plan that prunes the powerset before the
//! whole body is evaluated (exactly and in order) for each surviving subset.
//!
//! This is the evaluator's existential execution policy; the set-filter policy
//! for `{E \in SUBSET B : P(E)}` expressions lives in `subsetfilter`.

use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{BoundVars, DefId, Expr, ExprKind as H, LocalId, OpRef};
use tlx_value::ops;

use crate::env::Env;
use crate::eval::Ctx;
use crate::interp::Interp;
use crate::subsetfilter::{
    apply_constraint, recognize_constraint, Applied, CandidateState, Constraint, Target, MAX_EXPAND, MAX_PROBE_BASE,
};

/// A compiled leading prefix of an action existential binder's body
/// (`\E E \in SUBSET B : body`): the pure conjuncts that constrain `E`, used
/// to prune the powerset before the whole body is evaluated (exactly and in
/// order) for each surviving subset.
pub(crate) struct ExistsSubsetPlan {
    constraints: Vec<(Constraint, Env)>,
}

/// The pruned powerset search space of an [`ExistsSubsetPlan`].
pub(crate) struct ExistsSubsetNarrowing {
    pub(crate) required: Vec<usize>,
    pub(crate) optional: Vec<usize>,
    pub(crate) min_card: usize,
    pub(crate) max_card: usize,
}

impl ExistsSubsetNarrowing {
    pub(crate) fn is_empty(&self) -> bool {
        self.min_card > self.max_card || self.max_card < self.required.len() || self.min_card > self.required.len() + self.optional.len()
    }
}

/// Whether `set` is syntactically `SUBSET S`, whose bound the executable plan
/// can prune (`SUBSET` is a keyword, so no definition override hides it).
pub(crate) fn is_subset_bound(set: &Expr) -> bool {
    matches!(&*set.kind, H::Builtin { op: B::Subset, args } | H::Apply { op: OpRef::Builtin(B::Subset), args } if args.len() == 1)
}

/// The plan the action enumerator installs for a single-variable powerset
/// binder, or `None` when this thread runs the reference evaluation
/// (`Interp::without_effects`) or the body has no leading pure constraint.
/// The reference-mode gate lives only here, so the enumerator and the
/// diagnostic probe ([`Interp::prunes_powerset_binder`]) cannot disagree.
pub(crate) fn plan_for(ip: &Interp, vars: &BoundVars, body: &Expr, env: &Env) -> Option<ExistsSubsetPlan> {
    let BoundVars::Many(ls) = vars else { return None };
    let [var] = ls.as_slice() else { return None };
    plan_for_local(ip, *var, body, env, &[])
}

/// Like [`plan_for`], for one scalar binder variable `var` (including inside a
/// multi-binder existential), stopping before any leading conjunct that
/// mentions an unbound inner binder in `forbidden`.
pub(crate) fn plan_for_local(ip: &Interp, var: LocalId, body: &Expr, env: &Env, forbidden: &[LocalId]) -> Option<ExistsSubsetPlan> {
    if ip.bypass_fast_paths() {
        return None;
    }
    ExistsSubsetPlan::compile_local(ip, var, body, env, forbidden)
}

impl ExistsSubsetPlan {
    /// Compile the plan for the single binder variable `var` if at least one
    /// leading conjunct of `body` constrains it without referencing any local
    /// in `forbidden`.
    pub(crate) fn compile_local(ip: &Interp, var: LocalId, body: &Expr, env: &Env, forbidden: &[LocalId]) -> Option<Self> {
        let mut collector = PrefixCollector { ip, target: var, forbidden, out: Vec::new(), stopped: false };
        collector.collect(body, env, 0);
        (!collector.out.is_empty()).then_some(Self { constraints: collector.out })
    }

    /// Apply the prefix constraints to `base`'s powerset. `Ok(None)` leaves
    /// the caller to enumerate every subset (no constraint applied at
    /// runtime); `Ok(Some(narrowing))` streams the pruned space.
    pub(crate) fn narrow(
        &self,
        ip: &Arc<Interp>,
        cx: &Ctx,
        base: &ops::SubsetBase<'_>,
    ) -> tlx_value::Result<Option<ExistsSubsetNarrowing>> {
        if base.len() > MAX_PROBE_BASE {
            return Ok(None);
        }
        let mut state = CandidateState::new(base.len());
        let mut applied = 0usize;
        for (constraint, env) in &self.constraints {
            match apply_constraint(constraint, ip, env, cx, base, &mut state) {
                Applied::Consumed | Applied::TightenedKeepResidual => {
                    // A tightened bound is necessary, not sufficient: the
                    // caller evaluates the whole body on each survivor, so
                    // later constraints may still be applied.
                    applied += 1;
                    state.canonicalize();
                    if state.is_empty() {
                        return Ok(Some(ExistsSubsetNarrowing { required: Vec::new(), optional: Vec::new(), min_card: 1, max_card: 0 }));
                    }
                }
                Applied::Stop => break,
            }
        }
        if applied == 0 {
            return Ok(None);
        }
        Ok(Some(ExistsSubsetNarrowing {
            required: state.required,
            optional: state.optional,
            min_card: state.min_card,
            max_card: state.max_card,
        }))
    }
}

/// Records the subset constraints among the leading conjuncts of an
/// existential body in order, stopping at the first unrecognized conjunct or
/// reference to an unbound inner binder in `forbidden` so later constraints
/// are never moved ahead of an earlier guard that may fail first.
struct PrefixCollector<'a> {
    ip: &'a Interp,
    target: LocalId,
    forbidden: &'a [LocalId],
    out: Vec<(Constraint, Env)>,
    stopped: bool,
}

impl PrefixCollector<'_> {
    fn mentions_forbidden(&self, e: &Expr) -> bool {
        !self.forbidden.is_empty() && self.forbidden.iter().any(|&l| tlx_sema::visit::local_uses(&self.ip.prog, e, l) > 0)
    }

    fn collect(&mut self, e: &Expr, env: &Env, depth: usize) {
        if self.stopped {
            return;
        }
        if depth > MAX_EXPAND {
            // The expansion cut-off is a residual: constraints after it must not
            // be moved ahead of the wrapped expression (which may fail first).
            self.stopped = true;
            return;
        }
        match &*e.kind {
            H::And(es) => {
                for c in es {
                    self.collect(c, env, depth);
                    if self.stopped {
                        return;
                    }
                }
                return;
            }
            // Expand a pure top-level operator application so constraints defined
            // in a helper (`IsQuorum(Q) == Cardinality(Q) >= 3` at
            // `IsQuorum({Node(v) : v \in E})`) are recognized.
            H::Apply { op: OpRef::Def(d), args } => {
                if self.mentions_forbidden(e) {
                    self.stopped = true;
                    return;
                }
                if let Some((body, env2)) = expand_pure_call(self.ip, *d, args, env) {
                    self.collect(body, &env2, depth + 1);
                    return;
                }
            }
            _ => {}
        }
        if self.mentions_forbidden(e) {
            self.stopped = true;
            return;
        }
        match recognize_constraint(self.ip, e, Target::Local(self.target), env) {
            Some(kind) => self.out.push((kind, env.clone())),
            None => self.stopped = true,
        }
    }
}

/// The body of a pure, non-recursive operator application with its parameters
/// bound by name to the argument expressions (syntactic expansion only).
fn expand_pure_call<'a>(ip: &'a Interp, d: DefId, args: &'a [Expr], env: &'a Env) -> Option<(&'a Expr, Env)> {
    if args.is_empty() || ip.def_effectful(d) || ip.is_recursive(d) {
        return None;
    }
    let (rd, body) = ip.plain_op_body(d)?;
    let def = &ip.prog.defs[rd.idx()];
    if ip.prog.def_is_let(rd) || def.params.len() != args.len() || def.params.iter().any(|p| ip.prog.locals[p.idx()].arity > 0) {
        return None;
    }
    let mut env2 = ip.def_env(rd, env);
    for (p, a) in def.params.iter().zip(args) {
        env2 = env2.bind(*p, ip.bind_by_name(a, env));
    }
    Some((body, env2))
}
