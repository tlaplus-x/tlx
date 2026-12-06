//! Recognition and normalization of commutative-associative folds:
//! - recursive `CHOOSE` folds (`+` in `NormMode::Choose`; all 8 `AcOpKind` ops in `NormMode::Equiv`),
//! - `ACOp` classification and `chooses_first` selector recognition shared by `sym_totality`, `equiv_sym`, and `tlx-eval::model::autosym`.

use std::collections::HashMap;
use std::ops::{Deref, DerefMut};

use crate::{builtins::Builtin as B, hir::*, visit, Program};

use super::super::hir_util::{classify_extrema_ite, unwrap_tlc_eval, ExtremaKind};
use super::super::mentions_local;
use super::{EnvMap, NormMode, OpBinding, SymNormalizer};

/// Verified commutative-associative binary operator over finite sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AcOpKind {
    IntAdd,
    IntMul,
    IntMax,
    IntMin,
    SetCup,
    SetCap,
    BoolAnd,
    BoolOr,
}

impl AcOpKind {
    pub(in crate::optimize::phase) fn lean_ctor(self) -> &'static str {
        match self {
            Self::IntAdd => "ACOp.intAdd",
            Self::IntMul => "ACOp.intMul",
            Self::IntMax => "ACOp.intMax",
            Self::IntMin => "ACOp.intMin",
            Self::SetCup => "ACOp.setCup",
            Self::SetCap => "ACOp.setCap",
            Self::BoolAnd => "ACOp.boolAnd",
            Self::BoolOr => "ACOp.boolOr",
        }
    }

    fn build_op_body(self, p: LocalId, q: LocalId, span: Span) -> Expr {
        let lp = Expr::new(ExprKind::Local(p), span);
        let lq = Expr::new(ExprKind::Local(q), span);
        match self {
            Self::IntAdd => Expr::new(ExprKind::Builtin { op: B::Plus, args: vec![lp, lq] }, span),
            Self::IntMul => Expr::new(ExprKind::Builtin { op: B::Mul, args: vec![lp, lq] }, span),
            Self::IntMax => Expr::new(
                ExprKind::If {
                    cond: Expr::new(ExprKind::Builtin { op: B::Ge, args: vec![lp.clone(), lq.clone()] }, span),
                    then: lp,
                    els: lq,
                },
                span,
            ),
            Self::IntMin => Expr::new(
                ExprKind::If {
                    cond: Expr::new(ExprKind::Builtin { op: B::Le, args: vec![lp.clone(), lq.clone()] }, span),
                    then: lp,
                    els: lq,
                },
                span,
            ),
            Self::SetCup => Expr::new(ExprKind::Builtin { op: B::Cup, args: vec![lp, lq] }, span),
            Self::SetCap => Expr::new(ExprKind::Builtin { op: B::Cap, args: vec![lp, lq] }, span),
            Self::BoolAnd => Expr::new(ExprKind::And(vec![lp, lq]), span),
            Self::BoolOr => Expr::new(ExprKind::Or(vec![lp, lq]), span),
        }
    }
}

/// Classify a binary operator body with parameter list `[p, q]` as one of the
/// 8 certified commutative-associative operators (`+`, `*`, `max`, `min`, `\cup`,
/// `\cap`, `/\`, `\/`).
pub fn classify_ac_op_body(params: &[LocalId], body: &Expr) -> Option<AcOpKind> {
    let [p, q] = params else { return None };
    if p == q {
        return None;
    }
    let inner = unwrap_tlc_eval(body);
    let is_pq = |a: &Expr, b: &Expr| {
        matches!(
            (&*unwrap_tlc_eval(a).kind, &*unwrap_tlc_eval(b).kind),
            (ExprKind::Local(x), ExprKind::Local(y)) if (x == p && y == q) || (x == q && y == p)
        )
    };
    match &*inner.kind {
        ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 && is_pq(&args[0], &args[1]) => Some(AcOpKind::IntAdd),
        ExprKind::Builtin { op: B::Mul, args } if args.len() == 2 && is_pq(&args[0], &args[1]) => Some(AcOpKind::IntMul),
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 && is_pq(&args[0], &args[1]) => Some(AcOpKind::SetCup),
        ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 && is_pq(&args[0], &args[1]) => Some(AcOpKind::SetCap),
        ExprKind::And(es) if es.len() == 2 && is_pq(&es[0], &es[1]) => Some(AcOpKind::BoolAnd),
        ExprKind::Or(es) if es.len() == 2 && is_pq(&es[0], &es[1]) => Some(AcOpKind::BoolOr),
        ExprKind::If { cond, then, els } => {
            let (extrema, u, v) = classify_extrema_ite(cond, then, els)?;
            is_pq(u, v).then_some(match extrema {
                ExtremaKind::Max => AcOpKind::IntMax,
                ExtremaKind::Min => AcOpKind::IntMin,
            })
        }
        _ => None,
    }
}

/// Classify a normalized binary `LAMBDA p, q : body` as one of the 8 certified
/// commutative-associative operators (`+`, `*`, `max`, `min`, `\cup`, `\cap`, `/\`, `\/`).
pub(in crate::optimize::phase) fn classify_ac_op(e: &Expr) -> Option<AcOpKind> {
    let ExprKind::Lambda { params, body } = &*unwrap_tlc_eval(e).kind else { return None };
    classify_ac_op_body(params, body)
}

/// Whether a normalized unary `LAMBDA` is `LAMBDA s : CHOOSE x \in s : TRUE`,
/// matching `Interp::chooses_first`.
pub(in crate::optimize::phase) fn is_chooses_first_lambda(e: &Expr) -> bool {
    let ExprKind::Lambda { params, body } = &*unwrap_tlc_eval(e).kind else { return false };
    let [s] = params.as_slice() else { return false };
    matches!(
        &*unwrap_tlc_eval(body).kind,
        ExprKind::Choose { vars: BoundVars::Many(vs), set: Some(cset), body: cpred }
            if vs.len() == 1
                && matches!(&*unwrap_tlc_eval(cset).kind, ExprKind::Local(l) if l == s)
                && matches!(&*unwrap_tlc_eval(cpred).kind, ExprKind::Bool(true))
    )
}

/// Matched recursive `CHOOSE` fold `LET` step shared by `sym_norm` and
/// `tlx-eval::model::autosym::analyze::choices`.
pub struct RecFoldStep {
    pub ac: AcOpKind,
    pub choose_def: DefId,
    pub choose_expr: Expr,
    pub rec_def: Option<DefId>,
    pub helper_defs: Vec<DefId>,
    pub term_raw: Expr,
}

pub(super) struct RecFoldMatch {
    pub(super) base_raw: Expr,
    pub(super) step: RecFoldStep,
}

/// Scoped RAII guard restoring temporary `let_vals`, `let_at`, and `stack`
/// entries installed while expanding a recursive `CHOOSE` fold step (`CODE-12`).
struct FoldScopeGuard<'a, 'p> {
    norm: &'a mut SymNormalizer<'p>,
    choose_def: DefId,
    prev_choose: Option<Expr>,
    prev_let_at: Vec<(DefId, Option<Option<usize>>)>,
    stack_len: usize,
}

impl<'a, 'p> FoldScopeGuard<'a, 'p> {
    fn new(
        norm: &'a mut SymNormalizer<'p>,
        sum_id: DefId,
        step: &RecFoldStep,
        elem_var: LocalId,
        def_at: Option<usize>,
        span: Span,
    ) -> Self {
        let stack_len = norm.stack.len();
        norm.stack.push(sum_id);
        if let Some(r) = step.rec_def {
            norm.stack.push(r);
        }
        let prev_choose = norm.let_vals.insert(step.choose_def, Expr::new(ExprKind::Local(elem_var), span));
        let prev_let_at = step.helper_defs.iter().map(|&h| (h, norm.let_at.insert(h, def_at))).collect();
        Self { norm, choose_def: step.choose_def, prev_choose, prev_let_at, stack_len }
    }
}

impl<'p> Deref for FoldScopeGuard<'_, 'p> {
    type Target = SymNormalizer<'p>;
    fn deref(&self) -> &Self::Target {
        self.norm
    }
}

impl DerefMut for FoldScopeGuard<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.norm
    }
}

impl Drop for FoldScopeGuard<'_, '_> {
    fn drop(&mut self) {
        self.norm.stack.truncate(self.stack_len);
        match self.prev_choose.take() {
            Some(old) => {
                self.norm.let_vals.insert(self.choose_def, old);
            }
            None => {
                self.norm.let_vals.remove(&self.choose_def);
            }
        }
        for (h, old) in self.prev_let_at.drain(..).rev() {
            match old {
                Some(v) => {
                    self.norm.let_at.insert(h, v);
                }
                None => {
                    self.norm.let_at.remove(&h);
                }
            }
        }
    }
}

impl SymNormalizer<'_> {
    #[allow(clippy::too_many_arguments)]
    fn build_equiv_map_then_fold(
        &mut self,
        ac: AcOpKind,
        base: Expr,
        elem_var: LocalId,
        term: Expr,
        target_set: Expr,
        dom_superset: Option<Expr>,
        span: Span,
    ) -> Expr {
        let p = self.alloc_local();
        let q = self.alloc_local();
        let op_lam = Expr::new(ExprKind::Lambda { params: vec![p, q], body: ac.build_op_body(p, q, span) }, span);
        let f_lam = Expr::new(ExprKind::Lambda { params: vec![elem_var], body: term }, span);
        let s_param = self.alloc_local();
        let y_var = self.alloc_local();
        let choose_lam = Expr::new(
            ExprKind::Lambda {
                params: vec![s_param],
                body: Expr::new(
                    ExprKind::Choose {
                        vars: BoundVars::Many(vec![y_var]),
                        set: Some(Expr::new(ExprKind::Local(s_param), span)),
                        body: Expr::new(ExprKind::Bool(true), span),
                    },
                    span,
                ),
            },
            span,
        );
        let mut args = vec![op_lam, base, f_lam, choose_lam, target_set];
        if let Some(sup) = dom_superset {
            args.push(sup);
        }
        Expr::new(ExprKind::Builtin { op: B::MapThenFoldSet, args }, span)
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_rec_fold_expansion(
        &mut self,
        sum_id: DefId,
        s_local: LocalId,
        matched: &RecFoldMatch,
        target_set: Expr,
        dom_superset: Option<Expr>,
        scope: &EnvMap,
        op_scope: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        def_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        let emit_map_then_fold = self.mode == NormMode::Equiv || matches!(matched.step.ac, AcOpKind::IntMax | AcOpKind::IntMin);
        let base = if emit_map_then_fold {
            self.stack.push(sum_id);
            let b = self.expand(&matched.base_raw, scope, op_scope, cur_except, def_at, depth + 1);
            self.stack.pop();
            let b = b?;
            if mentions_local(&b, s_local) {
                return None;
            }
            Some(b)
        } else {
            None
        };
        let elem_var = self.alloc_local();
        let term = {
            let mut guard = FoldScopeGuard::new(self, sum_id, &matched.step, elem_var, def_at, span);
            guard.expand(&matched.step.term_raw, scope, op_scope, cur_except, def_at, depth + 1)?
        };
        if mentions_local(&term, s_local) {
            return None;
        }
        if emit_map_then_fold {
            Some(self.build_equiv_map_then_fold(matched.step.ac, base.unwrap(), elem_var, term, target_set, dom_superset, span))
        } else {
            self.fold_vars.insert(elem_var, dom_superset);
            Some(Expr::new(ExprKind::Choose { vars: BoundVars::Many(vec![elem_var]), set: Some(target_set), body: term }, span))
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn expand_op_fold(
        &mut self,
        sum_id: DefId,
        set_pos: usize,
        s_local: LocalId,
        matched: &RecFoldMatch,
        raw_args: &[Expr],
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        let d = &self.program.defs[sum_id.idx()];
        let target_set = self.expand(&raw_args[set_pos], env, op_env, cur_except, lex_at, depth + 1)?;
        let mut scope = env.clone();
        let mut op_scope = op_env.clone();
        scope.remove(&s_local);
        op_scope.remove(&s_local);
        for (j, (&param, raw)) in d.params.iter().zip(raw_args.iter()).enumerate() {
            if j == set_pos {
                continue;
            }
            self.bind_call_args(
                std::slice::from_ref(&param),
                std::slice::from_ref(raw),
                env,
                op_env,
                &mut scope,
                &mut op_scope,
                cur_except,
                lex_at,
                depth,
            )?;
        }
        let def_at = self.let_at.get(&sum_id).copied().unwrap_or(None);
        self.finish_rec_fold_expansion(sum_id, s_local, matched, target_set, None, &scope, &op_scope, cur_except, def_at, span, depth)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_expand_fn_fold(
        &mut self,
        sum_id: DefId,
        target_raw: &Expr,
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Option<Expr>> {
        if self.stack.contains(&sum_id) {
            return Some(None);
        }
        let d = &self.program.defs[sum_id.idx()];
        if !d.params.is_empty() {
            return None;
        }
        let DefKind::Fn { bounds, body } = &d.kind else { return None };
        let [Bound { vars: BoundVars::Many(svs), set: dom_set }] = bounds.as_slice() else { return None };
        let [s_local] = svs.as_slice() else { return None };
        let sum_only = self.mode == NormMode::Choose;
        let matched = match_rec_fold_body(self.program, sum_id, *s_local, None, body, sum_only, &|id| self.overrides.replaces_body(id))?;
        let ExprKind::Builtin { op: B::Subset, args: sub_args } = &*unwrap_tlc_eval(dom_set).kind else {
            return Some(None);
        };
        let [superset_raw] = sub_args.as_slice() else { return Some(None) };
        let def_at = self.let_at.get(&sum_id).copied().unwrap_or(None);
        let Some(target_set) = self.expand(target_raw, env, op_env, cur_except, lex_at, depth + 1) else {
            return Some(None);
        };
        let Some(superset) = self.expand(superset_raw, env, op_env, cur_except, def_at, depth + 1) else {
            return Some(None);
        };
        let mut scope = env.clone();
        scope.remove(s_local);
        Some(self.finish_rec_fold_expansion(
            sum_id,
            *s_local,
            &matched,
            target_set,
            Some(superset),
            &scope,
            op_env,
            cur_except,
            def_at,
            span,
            depth,
        ))
    }
}

/// Recognize the `LET defs IN body` recursive step of a commutative-associative
/// set fold over `s_local` inside definition `sum_id`.
///
/// Accepts:
/// - exactly one zero-parameter `choose_def == CHOOSE y \in S : TRUE`,
/// - optionally one zero-parameter `rec_def == f[S \ {choose_def}]` (or
///   `F(..., S \ {choose_def}, ...)`),
/// - any remaining non-recursive `LET` helper definitions `h_i` whose bodies do
///   not mention `S`, `rec_def`, `sum_id`, or `h_k` with `k >= i`,
/// - a step body combining `(rec_expr, term_expr)` (in either operand order) via
///   any of the 8 `AcOpKind` operations (`+`, `*`, `max`, `min`, `\cup`, `\cap`,
///   `/\`, `\/`) or a 2-parameter helper operator applying one of them.
pub fn match_rec_fold_let(
    program: &Program,
    sum_id: DefId,
    s_local: LocalId,
    op_params: Option<(&[LocalId], usize)>,
    defs: &[DefId],
    body: &Expr,
    is_overridden: &impl Fn(DefId) -> bool,
) -> Option<RecFoldStep> {
    if defs.is_empty() {
        return None;
    }
    let mut choose_match: Option<(DefId, Expr)> = None;
    for &def_id in defs {
        let def = &program.defs[def_id.idx()];
        let DefKind::Op(expr) = &def.kind else { return None };
        let inner = unwrap_tlc_eval(expr);
        if def.params.is_empty() && is_choose_any_from_local(inner, s_local) {
            if choose_match.is_some() {
                return None;
            }
            choose_match = Some((def_id, inner.clone()));
        }
    }
    let (choose_def, choose_expr) = choose_match?;

    let mut rec_def: Option<DefId> = None;
    let mut helper_defs = Vec::new();
    for &def_id in defs {
        if def_id == choose_def {
            continue;
        }
        let def = &program.defs[def_id.idx()];
        let DefKind::Op(expr) = &def.kind else { return None };
        if def.params.is_empty() && is_rec_call(sum_id, s_local, choose_def, op_params, unwrap_tlc_eval(expr)) {
            if rec_def.is_some() {
                return None;
            }
            rec_def = Some(def_id);
        } else {
            helper_defs.push(def_id);
        }
    }

    for (i, &h_id) in helper_defs.iter().enumerate() {
        let DefKind::Op(h_body) = &program.defs[h_id.idx()].kind else { return None };
        if expr_mentions_forbidden(program, h_body, s_local, sum_id, rec_def, choose_def, &helper_defs[i..], &mut Vec::new()) {
            return None;
        }
    }

    let (ac, lhs, rhs) = match_ac_step_expr(program, sum_id, body, is_overridden)?;
    let is_rec_side = |e: &Expr| {
        let u = unwrap_tlc_eval(e);
        is_rec_call(sum_id, s_local, choose_def, op_params, u)
            || rec_def.is_some_and(|r| matches!(&*u.kind, ExprKind::Apply { op: OpRef::Def(d), args } if *d == r && args.is_empty()))
    };
    for (call, term) in [(lhs, rhs), (rhs, lhs)] {
        if is_rec_side(call) && !expr_mentions_forbidden(program, term, s_local, sum_id, rec_def, choose_def, &[], &mut Vec::new()) {
            return Some(RecFoldStep { ac, choose_def, choose_expr, rec_def, helper_defs, term_raw: term.clone() });
        }
    }
    None
}

pub(super) fn match_rec_fold_body(
    program: &Program,
    sum_id: DefId,
    s_local: LocalId,
    op_params: Option<(&[LocalId], usize)>,
    body: &Expr,
    choose_mode: bool,
    is_overridden: &impl Fn(DefId) -> bool,
) -> Option<RecFoldMatch> {
    let ExprKind::If { cond, then, els } = &*unwrap_tlc_eval(body).kind else { return None };
    let (base_raw, step_branch) = if is_empty_set_eq(cond, s_local) {
        (then, els)
    } else if is_nonempty_set_check(cond, s_local) {
        (els, then)
    } else {
        return None;
    };
    let ExprKind::Let { defs, body: op_body } = &*unwrap_tlc_eval(step_branch).kind else { return None };
    let step = match_rec_fold_let(program, sum_id, s_local, op_params, defs, op_body, is_overridden)?;
    if choose_mode {
        match step.ac {
            AcOpKind::IntAdd => {
                if !matches!(&*unwrap_tlc_eval(base_raw).kind, ExprKind::Num(0)) {
                    return None;
                }
            }
            AcOpKind::IntMax | AcOpKind::IntMin => {}
            _ => return None,
        }
    }
    Some(RecFoldMatch { base_raw: base_raw.clone(), step })
}

fn is_choose_any_from_local(e: &Expr, s_local: LocalId) -> bool {
    matches!(
        &*e.kind,
        ExprKind::Choose { vars: BoundVars::Many(vs), set: Some(cset), body: cpred }
            if vs.len() == 1
                && matches!(&*unwrap_tlc_eval(cset).kind, ExprKind::Local(l) if *l == s_local)
                && matches!(&*unwrap_tlc_eval(cpred).kind, ExprKind::Bool(true))
    )
}

fn match_ac_step_expr<'a>(
    program: &Program,
    sum_id: DefId,
    e: &'a Expr,
    is_overridden: &impl Fn(DefId) -> bool,
) -> Option<(AcOpKind, &'a Expr, &'a Expr)> {
    let inner = unwrap_tlc_eval(e);
    match &*inner.kind {
        ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => Some((AcOpKind::IntAdd, &args[0], &args[1])),
        ExprKind::Builtin { op: B::Mul, args } if args.len() == 2 => Some((AcOpKind::IntMul, &args[0], &args[1])),
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => Some((AcOpKind::SetCup, &args[0], &args[1])),
        ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => Some((AcOpKind::SetCap, &args[0], &args[1])),
        ExprKind::And(es) if es.len() == 2 => Some((AcOpKind::BoolAnd, &es[0], &es[1])),
        ExprKind::Or(es) if es.len() == 2 => Some((AcOpKind::BoolOr, &es[0], &es[1])),
        ExprKind::If { cond, then, els } => {
            let (extrema, u, v) = classify_extrema_ite(cond, then, els)?;
            let ac = match extrema {
                ExtremaKind::Max => AcOpKind::IntMax,
                ExtremaKind::Min => AcOpKind::IntMin,
            };
            Some((ac, u, v))
        }
        ExprKind::Apply { op: OpRef::Def(op_def), args } if args.len() == 2 && *op_def != sum_id && !is_overridden(*op_def) => {
            let def = &program.defs[op_def.idx()];
            if def.builtin.is_some() {
                return None;
            }
            let DefKind::Op(op_body) = &def.kind else { return None };
            let ac = classify_ac_op_body(&def.params, op_body)?;
            Some((ac, &args[0], &args[1]))
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn expr_mentions_forbidden(
    program: &Program,
    e: &Expr,
    s_local: LocalId,
    sum_id: DefId,
    rec_def: Option<DefId>,
    choose_def: DefId,
    forbidden_defs: &[DefId],
    seen: &mut Vec<DefId>,
) -> bool {
    match &*e.kind {
        ExprKind::Local(l) if *l == s_local => return true,
        ExprKind::Apply { op: OpRef::Def(f), .. } | ExprKind::OpArg(OpRef::Def(f)) => {
            if *f == sum_id || rec_def == Some(*f) || forbidden_defs.contains(f) {
                return true;
            }
            if *f != choose_def && program.def_is_let(*f) && !seen.contains(f) {
                seen.push(*f);
                match &program.defs[f.idx()].kind {
                    DefKind::Op(b) => {
                        if expr_mentions_forbidden(program, b, s_local, sum_id, rec_def, choose_def, forbidden_defs, seen) {
                            return true;
                        }
                    }
                    DefKind::Fn { bounds, body: b } => {
                        if bounds
                            .iter()
                            .any(|bd| expr_mentions_forbidden(program, &bd.set, s_local, sum_id, rec_def, choose_def, forbidden_defs, seen))
                            || expr_mentions_forbidden(program, b, s_local, sum_id, rec_def, choose_def, forbidden_defs, seen)
                        {
                            return true;
                        }
                    }
                    DefKind::Pending => return true,
                }
            }
        }
        _ => {}
    }
    let mut found = false;
    visit::children(e, &mut |c| {
        found = found || expr_mentions_forbidden(program, c, s_local, sum_id, rec_def, choose_def, forbidden_defs, seen);
    });
    found
}

fn is_empty_set_eq(e: &Expr, s_local: LocalId) -> bool {
    let ExprKind::Builtin { op: B::Eq, args } = &*unwrap_tlc_eval(e).kind else { return false };
    let [a, b] = args.as_slice() else { return false };
    let is_s = |x: &Expr| matches!(&*unwrap_tlc_eval(x).kind, ExprKind::Local(l) if *l == s_local);
    let is_emp = |x: &Expr| matches!(&*unwrap_tlc_eval(x).kind, ExprKind::SetEnum(es) if es.is_empty());
    (is_s(a) && is_emp(b)) || (is_emp(a) && is_s(b))
}

fn is_nonempty_set_check(e: &Expr, s_local: LocalId) -> bool {
    match &*unwrap_tlc_eval(e).kind {
        ExprKind::Builtin { op: B::Neq, args } => {
            let [a, b] = args.as_slice() else { return false };
            let is_s = |x: &Expr| matches!(&*unwrap_tlc_eval(x).kind, ExprKind::Local(l) if *l == s_local);
            let is_emp = |x: &Expr| matches!(&*unwrap_tlc_eval(x).kind, ExprKind::SetEnum(es) if es.is_empty());
            (is_s(a) && is_emp(b)) || (is_emp(a) && is_s(b))
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => is_empty_set_eq(&args[0], s_local),
        _ => false,
    }
}

fn is_rec_call(sum_id: DefId, s_local: LocalId, choose_def: DefId, op_params: Option<(&[LocalId], usize)>, e: &Expr) -> bool {
    let is_s_minus_x = |arg: &Expr| -> bool {
        let ExprKind::Builtin { op: B::SetMinus, args } = &*unwrap_tlc_eval(arg).kind else { return false };
        let [lhs, rhs] = args.as_slice() else { return false };
        matches!(&*unwrap_tlc_eval(lhs).kind, ExprKind::Local(l) if *l == s_local)
            && matches!(
                &*unwrap_tlc_eval(rhs).kind,
                ExprKind::SetEnum(es)
                    if matches!(
                        es.as_slice(),
                        [item] if matches!(&*unwrap_tlc_eval(item).kind, ExprKind::Apply { op: OpRef::Def(d), args } if *d == choose_def && args.is_empty())
                    )
            )
    };
    match (op_params, &*unwrap_tlc_eval(e).kind) {
        (None, ExprKind::FnApp { func, args }) => {
            matches!(&*unwrap_tlc_eval(func).kind, ExprKind::Apply { op: OpRef::Def(d), args: fa } if *d == sum_id && fa.is_empty())
                && matches!(args.as_slice(), [arg] if is_s_minus_x(arg))
        }
        (Some((params, k)), ExprKind::Apply { op: OpRef::Def(d), args }) => {
            *d == sum_id
                && args.len() == params.len()
                && args.iter().enumerate().all(|(j, a)| {
                    if j == k {
                        is_s_minus_x(a)
                    } else {
                        matches!(&*unwrap_tlc_eval(a).kind, ExprKind::Local(l) if *l == params[j])
                    }
                })
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn loc(id: u32) -> Expr {
        Expr::new(ExprKind::Local(LocalId(id)), Span::default())
    }

    fn cmp(op: B, a: Expr, b: Expr) -> Expr {
        Expr::new(ExprKind::Builtin { op, args: vec![a, b] }, Span::default())
    }

    fn tlc_eval(e: Expr) -> Expr {
        Expr::new(ExprKind::Builtin { op: B::TLCEval, args: vec![e] }, Span::default())
    }

    fn not(e: Expr) -> Expr {
        Expr::new(ExprKind::Builtin { op: B::Not, args: vec![e] }, Span::default())
    }

    #[test]
    fn classify_extrema_ite_covers_all_spellings_and_rejects_asymmetric() {
        let u = loc(1);
        let v = loc(2);
        let plus_one = cmp(B::Plus, u.clone(), Expr::new(ExprKind::Num(1), Span::default()));
        let cases = [
            (cmp(B::Ge, u.clone(), v.clone()), u.clone(), v.clone(), ExtremaKind::Max),
            (cmp(B::Gt, u.clone(), v.clone()), u.clone(), v.clone(), ExtremaKind::Max),
            (cmp(B::Le, v.clone(), u.clone()), u.clone(), v.clone(), ExtremaKind::Max),
            (cmp(B::Lt, v.clone(), u.clone()), u.clone(), v.clone(), ExtremaKind::Max),
            (cmp(B::Le, u.clone(), v.clone()), v.clone(), u.clone(), ExtremaKind::Max),
            (cmp(B::Lt, u.clone(), v.clone()), v.clone(), u.clone(), ExtremaKind::Max),
            (cmp(B::Ge, v.clone(), u.clone()), v.clone(), u.clone(), ExtremaKind::Max),
            (cmp(B::Gt, v.clone(), u.clone()), v.clone(), u.clone(), ExtremaKind::Max),
            (not(cmp(B::Lt, u.clone(), v.clone())), u.clone(), v.clone(), ExtremaKind::Max),
            (cmp(B::Le, u.clone(), v.clone()), u.clone(), v.clone(), ExtremaKind::Min),
            (cmp(B::Lt, u.clone(), v.clone()), u.clone(), v.clone(), ExtremaKind::Min),
            (cmp(B::Ge, v.clone(), u.clone()), u.clone(), v.clone(), ExtremaKind::Min),
            (cmp(B::Gt, v.clone(), u.clone()), u.clone(), v.clone(), ExtremaKind::Min),
            (cmp(B::Ge, u.clone(), v.clone()), v.clone(), u.clone(), ExtremaKind::Min),
            (cmp(B::Gt, u.clone(), v.clone()), v.clone(), u.clone(), ExtremaKind::Min),
            (cmp(B::Le, v.clone(), u.clone()), v.clone(), u.clone(), ExtremaKind::Min),
            (cmp(B::Lt, v.clone(), u.clone()), v.clone(), u.clone(), ExtremaKind::Min),
            (not(cmp(B::Ge, u.clone(), v.clone())), u.clone(), v.clone(), ExtremaKind::Min),
        ];
        for (cond, then_br, else_br, expected) in cases {
            let (kind, _, _) = classify_extrema_ite(&tlc_eval(cond.clone()), &tlc_eval(then_br.clone()), &else_br)
                .unwrap_or_else(|| panic!("expected {expected:?} for {cond:?}"));
            assert_eq!(kind, expected);
            let ite = Expr::new(ExprKind::If { cond, then: then_br, els: else_br }, Span::default());
            let ac = classify_ac_op_body(&[LocalId(1), LocalId(2)], &ite).unwrap();
            assert_eq!(ac, if expected == ExtremaKind::Max { AcOpKind::IntMax } else { AcOpKind::IntMin });
        }

        // Asymmetric branch (`u + 1`) and volatile operands must be rejected.
        assert!(classify_extrema_ite(&cmp(B::Ge, u.clone(), v.clone()), &plus_one, &v).is_none());
        assert!(classify_extrema_ite(&cmp(B::Ge, u.clone(), v.clone()), &u, &u).is_none());
        let rand = Expr::new(ExprKind::Builtin { op: B::RandomElement, args: vec![u.clone()] }, Span::default());
        assert!(classify_extrema_ite(&cmp(B::Ge, rand.clone(), v.clone()), &rand, &v).is_none());
    }

    #[test]
    fn fold_scope_guard_restores_state_on_early_exit() {
        let dir = tlx_testkit::TempDir::with_spec(
            "fold-scope-guard",
            "---- MODULE Guard ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            "INIT Init\nNEXT Next\n",
        );
        let prog = Program::load(&dir.join("Guard.tla"), &[]).unwrap();
        let mut norm = SymNormalizer::new(&prog);
        let sum_id = DefId(0);
        let choose_def = DefId(1);
        let rec_def = DefId(2);
        let helper_a = DefId(3);
        let helper_b = DefId(4);
        let sentinel = Expr::new(ExprKind::Num(99), Span::default());
        norm.stack.push(DefId(7));
        norm.let_vals.insert(choose_def, sentinel.clone());
        norm.let_at.insert(helper_a, Some(42));

        let step = RecFoldStep {
            ac: AcOpKind::IntMax,
            choose_def,
            choose_expr: sentinel.clone(),
            rec_def: Some(rec_def),
            helper_defs: vec![helper_a, helper_b],
            term_raw: sentinel.clone(),
        };
        let early: Option<()> = {
            let guard = FoldScopeGuard::new(&mut norm, sum_id, &step, LocalId(5), Some(9), Span::default());
            assert_eq!(guard.stack, vec![DefId(7), sum_id, rec_def]);
            assert_eq!(guard.let_at.get(&helper_a), Some(&Some(9)));
            assert_eq!(guard.let_at.get(&helper_b), Some(&Some(9)));
            None
        };
        assert!(early.is_none());
        assert_eq!(norm.stack, vec![DefId(7)]);
        assert!(matches!(norm.let_vals.get(&choose_def).map(|e| &*e.kind), Some(ExprKind::Num(99))));
        assert_eq!(norm.let_at.get(&helper_a), Some(&Some(42)));
        assert!(!norm.let_at.contains_key(&helper_b));
    }
}
