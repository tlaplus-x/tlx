//! Shared structural HIR projection-path peeling for `optimize::phase` slot,
//! record-field, derived-state, and phase-liveness analyses (`CODE-08`).
//!
//! Peels nested `FnApp` and `Field` spines down to a root `Var(v)` (or
//! `Prime(Var(v))` when permitted by policy) in root-outward order without
//! evaluating index arguments, resolving local binders, or collapsing string
//! subscripts (`v["f"]`) into `.f` fields.

use std::sync::Arc;

use crate::builtins::Builtin as B;
use crate::hir::{ExceptKey, Expr, ExprKind, VarId};

use super::unwrap_tlc_eval;

/// Maximum number of `FnApp` / `Field` steps peeled by the default unbounded
/// slot-analysis policies (matching the historical 64-iteration loop: `0..=63`
/// steps plus the root variable).
pub(in crate::optimize::phase) const MAX_PROJECTION_STEPS: usize = 63;

/// One raw structural projection step peeled from nested `FnApp`, `Field`, or
/// `ExceptKey` paths, borrowing unevaluated index arguments verbatim.
#[derive(Clone, Copy, Debug)]
pub(in crate::optimize::phase) enum ProjStep<'a> {
    Index(&'a [Expr]),
    Field(&'a Arc<str>),
}

impl<'a> ProjStep<'a> {
    /// Borrow a structural projection step directly from an `EXCEPT` path segment.
    pub(in crate::optimize::phase) fn from_except_key(key: &'a ExceptKey) -> Self {
        match key {
            ExceptKey::Index(ixs) => Self::Index(ixs),
            ExceptKey::Field(f) => Self::Field(f),
        }
    }

    /// Return the borrowed field name when this step is written either as `.f`
    /// or as a direct literal string subscript `["f"]` (without unwrapping
    /// `TLCEval`).
    pub(in crate::optimize::phase) fn field_or_str_key(&self) -> Option<&'a Arc<str>> {
        match self {
            Self::Field(f) => Some(f),
            Self::Index([arg]) => match &*arg.kind {
                ExprKind::Str(f) => Some(f),
                _ => None,
            },
            Self::Index(_) => None,
        }
    }
}

/// A structural HIR projection path peeled from a root state variable outward:
/// `v[k1][k2].f` yields `root = v`, `root_primed = false`, and
/// `steps = [Index(&[k1]), Index(&[k2]), Field("f")]`.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct ProjectionPath<'a> {
    pub(in crate::optimize::phase) root: VarId,
    pub(in crate::optimize::phase) root_primed: bool,
    pub(in crate::optimize::phase) steps: Vec<ProjStep<'a>>,
}

/// How transparent wrapper builtins on spine receivers are handled while
/// peeling a [`ProjectionPath`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum WrapperPolicy {
    /// Do not strip wrapper builtins (`TLCEval(...)` stops peeling).
    Strict,
    /// Strip enclosing unary `TLCEval(...)` wrappers on the outer expression,
    /// intermediate spine receivers (`func` / `record`), and the root variable
    /// inside `Prime(...)`.
    StripTlcEval,
}

/// Whether a single `Prime` directly wrapping the root state variable (`v'`,
/// `v'[k]`, `v'.f`) is accepted.
///
/// Outer or mid-spine primes (`(v[k])'`, `(v[k])'.f`, `v''`) are always
/// rejected; callers that distinguish outer lookup primes from root primes
/// strip outer primes locally before calling [`peel_projection_spine`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum RootPrimePolicy {
    /// Reject any prime on the root variable.
    Forbid,
    /// Accept a single `Prime` directly around the root variable.
    Allow,
}

/// Per-caller wrapper, root-prime, and step-depth policy for
/// [`peel_projection_spine`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) struct ProjectionPolicy {
    pub(in crate::optimize::phase) wrappers: WrapperPolicy,
    pub(in crate::optimize::phase) root_prime: RootPrimePolicy,
    pub(in crate::optimize::phase) max_steps: usize,
}

impl ProjectionPolicy {
    /// Strip `TLCEval` wrappers, forbid primes, peel up to [`MAX_PROJECTION_STEPS`] steps.
    pub(in crate::optimize::phase) const TLCEVAL_UNPRIMED: Self =
        Self { wrappers: WrapperPolicy::StripTlcEval, root_prime: RootPrimePolicy::Forbid, max_steps: MAX_PROJECTION_STEPS };

    /// Strip `TLCEval` wrappers, allow a single prime on the root variable,
    /// peel up to [`MAX_PROJECTION_STEPS`] steps.
    pub(in crate::optimize::phase) const TLCEVAL_ALLOW_ROOT_PRIME: Self =
        Self { wrappers: WrapperPolicy::StripTlcEval, root_prime: RootPrimePolicy::Allow, max_steps: MAX_PROJECTION_STEPS };

    /// Strict (no wrapper stripping), forbid primes, peel up to `max_steps` steps.
    pub(in crate::optimize::phase) const fn strict_unprimed(max_steps: usize) -> Self {
        Self { wrappers: WrapperPolicy::Strict, root_prime: RootPrimePolicy::Forbid, max_steps }
    }

    /// Strict (no wrapper stripping), allow a single prime on the root variable,
    /// peel up to `max_steps` steps.
    pub(in crate::optimize::phase) const fn strict_allow_root_prime(max_steps: usize) -> Self {
        Self { wrappers: WrapperPolicy::Strict, root_prime: RootPrimePolicy::Allow, max_steps }
    }
}

fn unwrap_by_policy(e: &Expr, wrappers: WrapperPolicy) -> &Expr {
    match wrappers {
        WrapperPolicy::Strict => e,
        WrapperPolicy::StripTlcEval => unwrap_tlc_eval(e),
    }
}

/// Peel nested `FnApp` and `Field` projections down to a root `Var(v)` (or
/// `Prime(Var(v))` when permitted by `policy.root_prime`), returning a
/// [`ProjectionPath`] with `steps` in root-outward order (`v[k1][k2].f` ->
/// `[Index(&[k1]), Index(&[k2]), Field("f")]`).
///
/// Fails closed (`None`) on non-variable/computed roots, disallowed wrappers or
/// primes, double primes (`v''`), outer/mid-spine primes (`(v[k])'`), or spines
/// exceeding `policy.max_steps` projection steps.
pub(in crate::optimize::phase) fn peel_projection_spine<'a>(expr: &'a Expr, policy: ProjectionPolicy) -> Option<ProjectionPath<'a>> {
    let mut rev_steps = Vec::new();
    let mut cur = unwrap_by_policy(expr, policy.wrappers);
    loop {
        match &*cur.kind {
            ExprKind::Var(v) => {
                rev_steps.reverse();
                return Some(ProjectionPath { root: *v, root_primed: false, steps: rev_steps });
            }
            ExprKind::Builtin { op: B::Prime, args } if policy.root_prime == RootPrimePolicy::Allow && args.len() == 1 => {
                if let ExprKind::Var(v) = &*unwrap_by_policy(&args[0], policy.wrappers).kind {
                    rev_steps.reverse();
                    return Some(ProjectionPath { root: *v, root_primed: true, steps: rev_steps });
                }
                return None;
            }
            ExprKind::FnApp { func, args } => {
                if rev_steps.len() >= policy.max_steps {
                    return None;
                }
                rev_steps.push(ProjStep::Index(args));
                cur = unwrap_by_policy(func, policy.wrappers);
            }
            ExprKind::Field { record, field } => {
                if rev_steps.len() >= policy.max_steps {
                    return None;
                }
                rev_steps.push(ProjStep::Field(field));
                cur = unwrap_by_policy(record, policy.wrappers);
            }
            _ => return None,
        }
    }
}
