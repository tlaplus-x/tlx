//! Shared HIR strict-prefix child selection (`CODE-08`).
//!
//! Single owner of which subexpression(s) TLC evaluates first in statement and
//! expression positions before any branch, guard, short-circuit, or `KeepLazy`
//! receiver boundary. Consumed by:
//! - [`super::let_hoist`] (`StrictLetWalk::walk_stmt`, `walk_expr`, and
//!   `strictly_forces_local_first`)
//! - [`crate::lower::stmt::params`] (`walk_strict_stmt` and `walk_strict_expr`)
//!
//! Callers retain their own assignment knowledge, override checks, `LET`
//! ordering, pending-local tracking, multi-element vs. first-only literal
//! stopping rules, and branch-totality oracle.

use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, ExprKind as H};

/// Prefix of arguments evaluated before any intermediate argument type check
/// in `Arguments::Operator` builtins.
pub(in crate::lower) fn strict_op_arg_limit(op: B, len: usize) -> usize {
    match op {
        B::FoldFunctionOnSet => 3.min(len),
        B::SelectInSubSeq | B::SelectLastInSubSeq => 1.min(len),
        _ => len,
    }
}

/// Entry-point strict evaluation rule for an action statement `e`.
pub(in crate::lower) enum StmtEntry<'a> {
    /// First conjunct of `And`: recurse in statement position.
    AndFirst(&'a hir::Expr),
    /// Body of `Let`: callers with depth-bounded statement walks may recurse.
    LetBody(&'a hir::Expr),
    /// Single entry expression guaranteed to evaluate first before any branch
    /// or guard (`If` condition, `Case` first guard, `Quant` first domain).
    Expr(&'a hir::Expr),
    /// `Implies` antecedent (caller checks overrides when applicable).
    Implies(&'a hir::Expr),
    /// Binary `Eq` / `In` / `SubsetEq`: caller decides whether `lhs` is an
    /// unassigned assignment target (walk `rhs`) or a value predicate (walk `e`).
    AssignOrRel { op: B, lhs: &'a hir::Expr, rhs: &'a hir::Expr },
    /// Strict value/comparison builtin (`op.is_strict_value_op() || Not | Neq`):
    /// evaluate `e` in expression position.
    StrictBuiltin(B),
    /// No generic statement entry rule (caller handles `Apply` or stops).
    None,
}

/// Classify the entry-point strict child of action statement `e`.
pub(in crate::lower) fn strict_stmt_entry(e: &hir::Expr) -> StmtEntry<'_> {
    match &*e.kind {
        H::And(es) if !es.is_empty() => StmtEntry::AndFirst(&es[0]),
        H::Let { body, .. } => StmtEntry::LetBody(body),
        H::If { cond, .. } => StmtEntry::Expr(cond),
        H::Case { arms, .. } if !arms.is_empty() => StmtEntry::Expr(&arms[0].0),
        H::Quant { bounds, .. } if !bounds.is_empty() => StmtEntry::Expr(&bounds[0].set),
        H::Builtin { op: B::Implies, args } if !args.is_empty() => StmtEntry::Implies(&args[0]),
        H::Builtin { op: op @ (B::Eq | B::In | B::SubsetEq), args } if args.len() == 2 => {
            StmtEntry::AssignOrRel { op: *op, lhs: &args[0], rhs: &args[1] }
        }
        H::Builtin { op, .. } if op.is_strict_value_op() || matches!(op, B::Not | B::Neq) => StmtEntry::StrictBuiltin(*op),
        _ => StmtEntry::None,
    }
}

/// Strict left-to-right child selection for a compound HIR expression.
///
/// Leaves (`Bool`, `Num`, `Str`, `Var`, `Local`, `OpArg`, `Lambda`), `Let`,
/// and `Apply` carry caller-specific binding/environment rules and return
/// [`ExprPrefix::None`].
pub(in crate::lower) enum ExprPrefix<'a> {
    /// Exactly one child evaluates first before any branch, short-circuit, or
    /// fallible step (`And`/`Or` first arm, `If` condition, `Case` first guard,
    /// `Quant`/`SetMap`/`FnConstruct` first domain, `SetFilter` domain,
    /// `Choose` domain, `Except` base).
    Single(&'a hir::Expr),
    /// Record field projection `record.field`: `record` evaluates first;
    /// callers may treat the whole projection as total when `field` is
    /// statically known present on `record`.
    Field { record: &'a hir::Expr, field: &'a str },
    /// `Implies` antecedent (evaluated before short-circuit; caller checks
    /// overrides when applicable).
    Implies(&'a hir::Expr),
    /// Builtin application `op(args...)`: caller checks overrides/argument
    /// metadata and walks the strict value-argument prefix.
    Builtin { op: B, args: &'a [hir::Expr] },
    /// Function application `func[args...]`: `func` runs under `KeepLazy` and
    /// must not be forced strictly; callers may walk `args` in order only when
    /// `func` is trivially total.
    FnApp { func: &'a hir::Expr, args: &'a [hir::Expr] },
    /// Ordered sequence/set literal (`Tuple`, `SetEnum`): callers preserve
    /// their own multi-element vs. first-only stopping rule.
    SeqLiteral(&'a [hir::Expr]),
    /// Ordered record literal (`Record`): callers preserve their own
    /// multi-element vs. first-only stopping rule.
    RecordLiteral(&'a [(Arc<str>, hir::Expr)]),
    /// Leaf, `Let`, `Apply`, or non-strict form handled by the caller.
    None,
}

/// Classify the strict left-to-right child prefix of compound expression `e`.
pub(in crate::lower) fn strict_expr_prefix(e: &hir::Expr) -> ExprPrefix<'_> {
    match &*e.kind {
        H::And(es) | H::Or(es) if !es.is_empty() => ExprPrefix::Single(&es[0]),
        H::If { cond, .. } => ExprPrefix::Single(cond),
        H::Case { arms, .. } if !arms.is_empty() => ExprPrefix::Single(&arms[0].0),
        H::Quant { bounds, .. } | H::SetMap { bounds, .. } | H::FnConstruct { bounds, .. } if !bounds.is_empty() => {
            ExprPrefix::Single(&bounds[0].set)
        }
        H::SetFilter { bound, .. } => ExprPrefix::Single(&bound.set),
        H::Choose { set: Some(set), .. } => ExprPrefix::Single(set),
        H::Except { base, .. } => ExprPrefix::Single(base),
        H::Field { record, field } => ExprPrefix::Field { record, field },
        H::Builtin { op: B::Implies, args } if !args.is_empty() => ExprPrefix::Implies(&args[0]),
        H::Builtin { op, args } => ExprPrefix::Builtin { op: *op, args },
        H::FnApp { func, args } => ExprPrefix::FnApp { func, args },
        H::Tuple(es) | H::SetEnum(es) if !es.is_empty() => ExprPrefix::SeqLiteral(es),
        H::Record(fs) if !fs.is_empty() => ExprPrefix::RecordLiteral(fs),
        _ => ExprPrefix::None,
    }
}
