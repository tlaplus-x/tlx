//! Recognition and normalization of bounded finite `RECURSIVE` operators in `NormMode::Equiv`:
//! - inflationary finite-set fixpoints (`LET nxt == S \cup step(S) IN IF nxt = S THEN S ELSE F(nxt)`),
//! - bounded tail-recursive operators (`IF cond(x) THEN F(step(x)) ELSE base(x)`,
//!   including first-order multi-parameter `LET`/`CASE` wrappers),
//! - bounded first-order branching / DAG recursion (`LetRec`) with automatic inlining
//!   of non-self-recursive helpers inside mutual `RECURSIVE` groups.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::{builtins::Builtin as B, hir::*, visit, Program};

use super::{EnvMap, OpBinding, SymNormalizer};

const MAX_SCC_DEFS: usize = 64;
const MAX_SCC_WORK: usize = 4_096;

/// Kind of bounded recursive operator normalized in `NormMode::Equiv`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum RecOpKind {
    /// `Apply { op: Def(id), args: [init, Lambda([s], step)] }`
    FixSet,
    /// `Apply { op: Def(id), args: [init, Lambda([x], If { cond, then: step, els: base })] }`
    IterRec,
    /// `Apply { op: Def(id), args: [init, Lambda([x], body)] }` with 1-arg self-calls
    /// `Apply { op: Def(id), args: [arg] }` inside `body`.
    LetRec,
}

pub(super) struct ActiveRec {
    pub(super) def_id: DefId,
    pub(super) varying: usize,
    pub(super) invariant_args: Vec<Option<Expr>>,
    pub(super) saw_rec_call: bool,
}

pub(super) struct FixSetMatch {
    pub(super) step_raw: Expr,
}

pub(super) struct IterRecMatch {
    pub(super) cond_raw: Expr,
    pub(super) step_raw: Expr,
    pub(super) base_raw: Expr,
    pub(super) negate_cond: bool,
}

enum RecAnchor {
    /// `def_id` is a 1-node feedback vertex of its SCC; removing it leaves `helpers` acyclic.
    Anchor { helpers: BTreeSet<DefId> },
    /// `def_id` is a non-anchor helper in an SCC that has a 1-node feedback vertex elsewhere.
    Helper,
}

fn is_nxt_ref(e: &Expr, nxt_def: DefId) -> bool {
    matches!(&*e.kind, ExprKind::Apply { op: OpRef::Def(d), args } if *d == nxt_def && args.is_empty())
}

fn is_local_ref(e: &Expr, local: LocalId) -> bool {
    matches!(&*e.kind, ExprKind::Local(l) if *l == local)
}

fn is_eq_nxt_s(e: &Expr, nxt_def: DefId, s_local: LocalId) -> bool {
    let ExprKind::Builtin { op: B::Eq, args } = &*e.kind else { return false };
    let [a, b] = args.as_slice() else { return false };
    (is_nxt_ref(a, nxt_def) && is_local_ref(b, s_local)) || (is_local_ref(a, s_local) && is_nxt_ref(b, nxt_def))
}

fn is_neq_nxt_s(e: &Expr, nxt_def: DefId, s_local: LocalId) -> bool {
    match &*e.kind {
        ExprKind::Builtin { op: B::Neq, args } => {
            let [a, b] = args.as_slice() else { return false };
            (is_nxt_ref(a, nxt_def) && is_local_ref(b, s_local)) || (is_local_ref(a, s_local) && is_nxt_ref(b, nxt_def))
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => is_eq_nxt_s(&args[0], nxt_def, s_local),
        _ => false,
    }
}

fn extract_tail_rec_arg<'a>(e: &'a Expr, def_id: DefId, params: &[LocalId], k: usize) -> Option<&'a Expr> {
    let ExprKind::Apply { op: OpRef::Def(d), args } = &*e.kind else { return None };
    if *d != def_id || args.len() != params.len() {
        return None;
    }
    for (j, arg) in args.iter().enumerate() {
        if j != k && !is_local_ref(arg, params[j]) {
            return None;
        }
    }
    Some(&args[k])
}

pub(super) fn match_fix_set_body(program: &Program, def_id: DefId, params: &[LocalId], k: usize, body: &Expr) -> Option<FixSetMatch> {
    let s_local = params[k];
    let ExprKind::Let { defs, body: if_expr } = &*body.kind else { return None };
    let [nxt_def] = defs.as_slice() else { return None };
    let nd = &program.defs[nxt_def.idx()];
    if !nd.params.is_empty() {
        return None;
    }
    let DefKind::Op(nxt_rhs) = &nd.kind else { return None };
    let ExprKind::Builtin { op: B::Cup, args } = &*nxt_rhs.kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    let step_raw = if is_local_ref(a, s_local) {
        b.clone()
    } else if is_local_ref(b, s_local) {
        a.clone()
    } else {
        return None;
    };
    let ExprKind::If { cond, then, els } = &*if_expr.kind else { return None };
    let is_ret = |e: &Expr| is_local_ref(e, s_local) || is_nxt_ref(e, *nxt_def);
    let is_rec_nxt = |e: &Expr| extract_tail_rec_arg(e, def_id, params, k).is_some_and(|arg| is_nxt_ref(arg, *nxt_def));
    let ok = (is_eq_nxt_s(cond, *nxt_def, s_local) && is_ret(then) && is_rec_nxt(els))
        || (is_neq_nxt_s(cond, *nxt_def, s_local) && is_rec_nxt(then) && is_ret(els));
    ok.then_some(FixSetMatch { step_raw })
}

pub(super) fn match_iter_rec_body(def_id: DefId, params: &[LocalId], k: usize, body: &Expr) -> Option<IterRecMatch> {
    let ExprKind::If { cond, then, els } = &*body.kind else { return None };
    if let Some(step_raw) = extract_tail_rec_arg(then, def_id, params, k) {
        return Some(IterRecMatch { cond_raw: cond.clone(), step_raw: step_raw.clone(), base_raw: els.clone(), negate_cond: false });
    }
    if let Some(step_raw) = extract_tail_rec_arg(els, def_id, params, k) {
        return Some(IterRecMatch { cond_raw: cond.clone(), step_raw: step_raw.clone(), base_raw: then.clone(), negate_cond: true });
    }
    None
}

fn collect_direct_callees(
    program: &Program,
    root: DefId,
    is_overridden: &impl Fn(DefId) -> bool,
    budget: &mut usize,
) -> Option<BTreeSet<DefId>> {
    fn walk(program: &Program, e: &Expr, is_overridden: &impl Fn(DefId) -> bool, budget: &mut usize, out: &mut BTreeSet<DefId>) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match &*e.kind {
            ExprKind::Apply { op: OpRef::Def(callee), .. } | ExprKind::OpArg(OpRef::Def(callee)) => {
                if !is_overridden(*callee) && program.defs[callee.idx()].builtin.is_none() {
                    out.insert(*callee);
                }
            }
            ExprKind::Let { defs, .. } => {
                for &ld in defs {
                    if let DefKind::Op(lb) = &program.defs[ld.idx()].kind {
                        if !walk(program, lb, is_overridden, budget, out) {
                            return false;
                        }
                    }
                }
            }
            _ => {}
        }
        let mut ok = true;
        visit::children(e, &mut |c| {
            if ok && !walk(program, c, is_overridden, budget, out) {
                ok = false;
            }
        });
        ok
    }

    let mut out = BTreeSet::new();
    let d = &program.defs[root.idx()];
    if d.builtin.is_some() || is_overridden(root) {
        return Some(out);
    }
    match &d.kind {
        DefKind::Op(body) => {
            if !walk(program, body, is_overridden, budget, &mut out) {
                return None;
            }
        }
        DefKind::Fn { bounds, body } => {
            for b in bounds {
                if !walk(program, &b.set, is_overridden, budget, &mut out) {
                    return None;
                }
            }
            if !walk(program, body, is_overridden, budget, &mut out) {
                return None;
            }
        }
        DefKind::Pending => return None,
    }
    Some(out)
}

fn subset_is_acyclic(adj: &HashMap<DefId, BTreeSet<DefId>>, nodes: &BTreeSet<DefId>, skip: DefId) -> bool {
    // 0 = unvisited, 1 = visiting, 2 = done
    let mut color: HashMap<DefId, u8> = HashMap::new();
    for &start in nodes {
        if start == skip || color.contains_key(&start) {
            continue;
        }
        let mut stack: Vec<(DefId, bool)> = vec![(start, false)];
        while let Some((u, exiting)) = stack.pop() {
            if exiting {
                color.insert(u, 2);
                continue;
            }
            match color.get(&u).copied().unwrap_or(0) {
                2 => continue,
                1 => return false,
                _ => {
                    color.insert(u, 1);
                    stack.push((u, true));
                    if let Some(nbrs) = adj.get(&u) {
                        for &v in nbrs {
                            if v == skip || !nodes.contains(&v) {
                                continue;
                            }
                            match color.get(&v).copied().unwrap_or(0) {
                                1 => return false,
                                0 => stack.push((v, false)),
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
    }
    true
}

/// Analyze `def_id`'s call-graph strongly connected component:
/// - If removing `def_id` makes its SCC acyclic, `def_id` is an anchor (`Anchor`)
///   whose remaining SCC members are non-self-recursive helpers safe to inline.
/// - If another single node in the SCC breaks all cycles, `def_id` is a `Helper`
///   that should be inlined normally so the anchor handles recursion.
fn classify_rec_anchor(program: &Program, def_id: DefId, is_overridden: &impl Fn(DefId) -> bool) -> Option<RecAnchor> {
    let mut adj: HashMap<DefId, BTreeSet<DefId>> = HashMap::new();
    let mut queue = vec![def_id];
    let mut budget = MAX_SCC_WORK;
    while let Some(u) = queue.pop() {
        if adj.contains_key(&u) {
            continue;
        }
        if adj.len() >= MAX_SCC_DEFS {
            return None;
        }
        let callees = collect_direct_callees(program, u, is_overridden, &mut budget)?;
        for &v in &callees {
            if !adj.contains_key(&v) {
                queue.push(v);
            }
        }
        adj.insert(u, callees);
    }
    // Reverse reachability to `def_id` inside the forward-reachable subgraph gives its SCC.
    let mut rev: HashMap<DefId, Vec<DefId>> = HashMap::new();
    for (&u, vs) in &adj {
        for &v in vs {
            rev.entry(v).or_default().push(u);
        }
    }
    let mut scc = BTreeSet::new();
    let mut rstack = Vec::new();
    if let Some(preds) = rev.get(&def_id) {
        for &p in preds {
            rstack.push(p);
        }
    }
    while let Some(u) = rstack.pop() {
        if scc.insert(u) {
            if let Some(preds) = rev.get(&u) {
                for &p in preds {
                    rstack.push(p);
                }
            }
        }
    }
    if !scc.contains(&def_id) {
        return None;
    }
    if subset_is_acyclic(&adj, &scc, def_id) {
        let mut helpers = scc;
        helpers.remove(&def_id);
        return Some(RecAnchor::Anchor { helpers });
    }
    // Not a feedback vertex itself; check if another single node breaks all SCC cycles.
    if scc.iter().any(|&cand| cand != def_id && subset_is_acyclic(&adj, &scc, cand)) {
        return Some(RecAnchor::Helper);
    }
    None
}

/// Statically identify the unique varying parameter index `k` of a first-order
/// recursive operator `def_id`, tracking unchanged parameter forwarding through
/// non-anchor SCC helpers and local `LET` bindings.
fn find_varying_param(program: &Program, def_id: DefId, helpers: &BTreeSet<DefId>) -> Option<usize> {
    let d = &program.defs[def_id.idx()];
    if d.params.is_empty() || d.params.iter().any(|p| program.locals[p.idx()].arity != 0) {
        return None;
    }
    let DefKind::Op(body) = &d.kind else { return None };
    let mut varies = vec![false; d.params.len()];
    let mut saw_call = false;
    let mut budget = MAX_SCC_WORK;

    #[allow(clippy::too_many_arguments)]
    fn walk(
        program: &Program,
        def_id: DefId,
        arity: usize,
        helpers: &BTreeSet<DefId>,
        e: &Expr,
        lmap: &HashMap<LocalId, usize>,
        let_alias: &HashMap<DefId, usize>,
        visiting: &mut HashSet<DefId>,
        varies: &mut [bool],
        saw_call: &mut bool,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        let param_idx_of = |expr: &Expr, lm: &HashMap<LocalId, usize>, la: &HashMap<DefId, usize>| -> Option<usize> {
            match &*expr.kind {
                ExprKind::Local(l) => lm.get(l).copied(),
                ExprKind::Apply { op: OpRef::Def(ld), args } if args.is_empty() => la.get(ld).copied(),
                _ => None,
            }
        };
        match &*e.kind {
            ExprKind::Let { defs, body } => {
                let mut inner_alias = let_alias.clone();
                for &ld in defs {
                    let ldef = &program.defs[ld.idx()];
                    if let DefKind::Op(lb) = &ldef.kind {
                        if !walk(program, def_id, arity, helpers, lb, lmap, &inner_alias, visiting, varies, saw_call, budget) {
                            return false;
                        }
                        if ldef.params.is_empty() {
                            if let Some(j) = param_idx_of(lb, lmap, &inner_alias) {
                                inner_alias.insert(ld, j);
                            }
                        }
                    }
                }
                return walk(program, def_id, arity, helpers, body, lmap, &inner_alias, visiting, varies, saw_call, budget);
            }
            ExprKind::Apply { op: OpRef::Def(callee), args } if *callee == def_id => {
                if args.len() != arity {
                    return false;
                }
                *saw_call = true;
                for (j, arg) in args.iter().enumerate() {
                    if param_idx_of(arg, lmap, let_alias) != Some(j) {
                        varies[j] = true;
                    }
                }
                for arg in args {
                    if !walk(program, def_id, arity, helpers, arg, lmap, let_alias, visiting, varies, saw_call, budget) {
                        return false;
                    }
                }
                return true;
            }
            ExprKind::Apply { op: OpRef::Def(callee), args } if helpers.contains(callee) => {
                for arg in args {
                    if !walk(program, def_id, arity, helpers, arg, lmap, let_alias, visiting, varies, saw_call, budget) {
                        return false;
                    }
                }
                let cd = &program.defs[callee.idx()];
                let DefKind::Op(cbody) = &cd.kind else { return false };
                if cd.params.len() != args.len() || !visiting.insert(*callee) {
                    return false;
                }
                let mut child_lmap = HashMap::new();
                for (&p, arg) in cd.params.iter().zip(args.iter()) {
                    if let Some(j) = param_idx_of(arg, lmap, let_alias) {
                        child_lmap.insert(p, j);
                    }
                }
                let ok = walk(program, def_id, arity, helpers, cbody, &child_lmap, &HashMap::new(), visiting, varies, saw_call, budget);
                visiting.remove(callee);
                return ok;
            }
            _ => {}
        }
        let mut ok = true;
        visit::children(e, &mut |c| {
            if ok {
                ok = walk(program, def_id, arity, helpers, c, lmap, let_alias, visiting, varies, saw_call, budget);
            }
        });
        ok
    }

    let lmap: HashMap<LocalId, usize> = d.params.iter().enumerate().map(|(j, &p)| (p, j)).collect();
    let mut visiting = HashSet::new();
    if !walk(program, def_id, d.params.len(), helpers, body, &lmap, &HashMap::new(), &mut visiting, &mut varies, &mut saw_call, &mut budget)
        || !saw_call
    {
        return None;
    }
    let varying: Vec<usize> = varies.iter().enumerate().filter_map(|(j, &v)| v.then_some(j)).collect();
    match varying.as_slice() {
        [k] => Some(*k),
        [] if d.params.len() == 1 => Some(0),
        _ => None,
    }
}

fn expr_mentions_def(e: &Expr, def_id: DefId) -> bool {
    if matches!(&*e.kind, ExprKind::Apply { op: OpRef::Def(d), .. } if *d == def_id) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |c| {
        if !found && expr_mentions_def(c, def_id) {
            found = true;
        }
    });
    found
}

fn match_rec_call_arg(e: &Expr, def_id: DefId) -> Option<&Expr> {
    let ExprKind::Apply { op: OpRef::Def(d), args } = &*e.kind else { return None };
    if *d == def_id && args.len() == 1 && !expr_mentions_def(&args[0], def_id) {
        Some(&args[0])
    } else {
        None
    }
}

/// If `body` is a single-branch tail recursion (`IF cond THEN RecCall(step) ELSE base`,
/// its flipped form, or a 1-arm `CASE cond -> ... [] OTHER -> ...`), extract
/// `(cond, step, base)` so we reuse `EquivRule.Expr.iterRec` (`CODE-08`).
fn extract_simple_iter_rec(def_id: DefId, body: &Expr, span: Span) -> Option<(Expr, Expr, Expr)> {
    let (cond, then_e, els_e) = match &*body.kind {
        ExprKind::If { cond, then, els } => (cond, then, els),
        ExprKind::Case { arms, other: Some(other) } if arms.len() == 1 => (&arms[0].0, &arms[0].1, other),
        _ => return None,
    };
    if expr_mentions_def(cond, def_id) {
        return None;
    }
    if let Some(step) = match_rec_call_arg(then_e, def_id) {
        if !expr_mentions_def(els_e, def_id) {
            return Some((cond.clone(), step.clone(), els_e.clone()));
        }
    }
    if let Some(step) = match_rec_call_arg(els_e, def_id) {
        if !expr_mentions_def(then_e, def_id) {
            let neg = Expr::new(ExprKind::Builtin { op: B::Not, args: vec![cond.clone()] }, span);
            return Some((neg, step.clone(), then_e.clone()));
        }
    }
    None
}

impl SymNormalizer<'_> {
    /// Intercept a self-recursive call to the currently active `ActiveRec`
    /// anchor and lower it to a 1-arg self-call marker `Apply { op: Def(id), args: [arg_k] }`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn expand_active_rec_call(
        &mut self,
        def_id: DefId,
        raw_args: &[Expr],
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        let (arity, varying, inv_args) = {
            let active = self.active_rec.last()?;
            if active.def_id != def_id {
                return None;
            }
            (active.invariant_args.len(), active.varying, active.invariant_args.clone())
        };
        if raw_args.len() != arity {
            return None;
        }
        let expanded: Vec<Expr> =
            raw_args.iter().map(|a| self.expand(a, env, op_env, cur_except, lex_at, depth + 1)).collect::<Option<_>>()?;
        for (j, exp) in expanded.iter().enumerate() {
            if j != varying && !crate::optimize::phase::expr_structurally_eq(exp, inv_args[j].as_ref()?) {
                return None;
            }
        }
        self.active_rec.last_mut()?.saw_rec_call = true;
        Some(Expr::new(ExprKind::Apply { op: OpRef::Def(def_id), args: vec![expanded[varying].clone()] }, span))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn expand_fix_set(
        &mut self,
        def_id: DefId,
        k: usize,
        matched: &FixSetMatch,
        raw_args: &[Expr],
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        if self.rec_ops.get(&def_id).is_some_and(|&prev| prev != RecOpKind::FixSet) {
            return None;
        }
        let d = &self.program.defs[def_id.idx()];
        let s_local = d.params[k];
        let init = self.expand(&raw_args[k], env, op_env, cur_except, lex_at, depth + 1)?;
        let mut scope = env.clone();
        let mut op_scope = op_env.clone();
        scope.remove(&s_local);
        op_scope.remove(&s_local);
        for (j, (&param, raw)) in d.params.iter().zip(raw_args.iter()).enumerate() {
            if j == k {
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
        let s_var = self.alloc_local();
        scope.insert(s_local, (Expr::new(ExprKind::Local(s_var), span), cur_except));
        let def_at = self.let_at.get(&def_id).copied().unwrap_or(None);
        self.stack.push(def_id);
        let step = self.expand(&matched.step_raw, &scope, &op_scope, cur_except, def_at, depth + 1);
        self.stack.pop();
        let step = step?;
        self.rec_ops.insert(def_id, RecOpKind::FixSet);
        let step_lam = Expr::new(ExprKind::Lambda { params: vec![s_var], body: step }, span);
        Some(Expr::new(ExprKind::Apply { op: OpRef::Def(def_id), args: vec![init, step_lam] }, span))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn expand_iter_rec(
        &mut self,
        def_id: DefId,
        k: usize,
        matched: &IterRecMatch,
        raw_args: &[Expr],
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        if self.rec_ops.get(&def_id).is_some_and(|&prev| prev != RecOpKind::IterRec) {
            return None;
        }
        let d = &self.program.defs[def_id.idx()];
        let x_local = d.params[k];
        let init = self.expand(&raw_args[k], env, op_env, cur_except, lex_at, depth + 1)?;
        let mut scope = env.clone();
        let mut op_scope = op_env.clone();
        scope.remove(&x_local);
        op_scope.remove(&x_local);
        for (j, (&param, raw)) in d.params.iter().zip(raw_args.iter()).enumerate() {
            if j == k {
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
        let x_var = self.alloc_local();
        scope.insert(x_local, (Expr::new(ExprKind::Local(x_var), span), cur_except));
        let def_at = self.let_at.get(&def_id).copied().unwrap_or(None);
        self.stack.push(def_id);
        let cond = self.expand(&matched.cond_raw, &scope, &op_scope, cur_except, def_at, depth + 1);
        let step = self.expand(&matched.step_raw, &scope, &op_scope, cur_except, def_at, depth + 1);
        let base = self.expand(&matched.base_raw, &scope, &op_scope, cur_except, def_at, depth + 1);
        self.stack.pop();
        let (mut cond, step, base) = (cond?, step?, base?);
        if matched.negate_cond {
            cond = Expr::new(ExprKind::Builtin { op: B::Not, args: vec![cond] }, span);
        }
        self.rec_ops.insert(def_id, RecOpKind::IterRec);
        let body = Expr::new(ExprKind::If { cond, then: step, els: base }, span);
        let step_lam = Expr::new(ExprKind::Lambda { params: vec![x_var], body }, span);
        Some(Expr::new(ExprKind::Apply { op: OpRef::Def(def_id), args: vec![init, step_lam] }, span))
    }

    /// Normalize a first-order multi-parameter recursive operator (after inlining
    /// `LET`s and non-self-recursive SCC helpers):
    /// - Returns `Ok(None)` if `def_id` is a non-anchor SCC helper (caller should
    ///   inline it normally) or not a supported first-order recursion.
    /// - Returns `Ok(Some(expr))` on successful `IterRec` or `LetRec` lowering.
    /// - Returns `Err(())` if expansion of a matched anchor failed closed.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_expand_first_order_rec(
        &mut self,
        def_id: DefId,
        raw_args: &[Expr],
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Result<Option<Expr>, ()> {
        let Some(anchor) = classify_rec_anchor(self.program, def_id, &|did| self.overrides.replaces_body(did)) else {
            return Ok(None);
        };
        let RecAnchor::Anchor { helpers } = anchor else {
            return Ok(None);
        };
        let Some(k) = find_varying_param(self.program, def_id, &helpers) else {
            return Ok(None);
        };
        let d = &self.program.defs[def_id.idx()];
        let DefKind::Op(raw_body) = &d.kind else { return Ok(None) };
        let init = self.expand(&raw_args[k], env, op_env, cur_except, lex_at, depth + 1).ok_or(())?;
        let mut scope = env.clone();
        let mut op_scope = op_env.clone();
        let x_local = d.params[k];
        scope.remove(&x_local);
        op_scope.remove(&x_local);
        let mut inv_args = vec![None; d.params.len()];
        for (j, (&param, raw)) in d.params.iter().zip(raw_args.iter()).enumerate() {
            if j == k {
                continue;
            }
            let val = self.expand(raw, env, op_env, cur_except, lex_at, depth + 1).ok_or(())?;
            scope.insert(param, (val.clone(), cur_except));
            op_scope.remove(&param);
            inv_args[j] = Some(val);
        }
        let x_var = self.alloc_local();
        scope.insert(x_local, (Expr::new(ExprKind::Local(x_var), span), cur_except));
        let def_at = self.let_at.get(&def_id).copied().unwrap_or(None);

        // Isolate `self.stack` so an outer SCC helper that invoked `def_id`
        // (e.g., `ValueOfSendBlock -> BalanceAt -> ValueOfSendBlock`) can be
        // inlined once inside `def_id`'s body while `active_rec` cuts `def_id`.
        let saved_stack = std::mem::take(&mut self.stack);
        self.active_rec.push(ActiveRec { def_id, varying: k, invariant_args: inv_args, saw_rec_call: false });
        let body_res = self.expand(raw_body, &scope, &op_scope, cur_except, def_at, depth + 1);
        let active = self.active_rec.pop().expect("balanced active_rec push/pop");
        self.stack = saved_stack;

        let body = body_res.ok_or(())?;
        if !active.saw_rec_call {
            return Err(());
        }
        if let Some((cond, step, base)) = extract_simple_iter_rec(def_id, &body, span) {
            if self.rec_ops.get(&def_id).is_some_and(|&prev| prev != RecOpKind::IterRec) {
                return Err(());
            }
            self.rec_ops.insert(def_id, RecOpKind::IterRec);
            let iter_body = Expr::new(ExprKind::If { cond, then: step, els: base }, span);
            let step_lam = Expr::new(ExprKind::Lambda { params: vec![x_var], body: iter_body }, span);
            return Ok(Some(Expr::new(ExprKind::Apply { op: OpRef::Def(def_id), args: vec![init, step_lam] }, span)));
        }
        if self.rec_ops.get(&def_id).is_some_and(|&prev| prev != RecOpKind::LetRec) {
            return Err(());
        }
        self.rec_ops.insert(def_id, RecOpKind::LetRec);
        let body_lam = Expr::new(ExprKind::Lambda { params: vec![x_var], body }, span);
        Ok(Some(Expr::new(ExprKind::Apply { op: OpRef::Def(def_id), args: vec![init, body_lam] }, span)))
    }
}
