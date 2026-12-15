//! Structural set recursion lowered to an integer fold.
//!
//! The sum idiom of specifications that do not use the Folds module,
//!
//! ```tla
//! Sum(S, f) == LET RECURSIVE S2(_)
//!                  S2(T) == IF T = {} THEN 0
//!                           ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
//!              IN S2(S)
//! ```
//!
//! visits every element of `T` once. The general path unrolls it
//! `RECURSION_UNROLL` levels and leaves the rest of the set to the
//! interpreter, which boxes the sum and, through region widening, every
//! quantifier around it, so the action runs on the host. For addends of one
//! sign that are independent of `T` and `S2`, pure, and non-action-level, it
//! is the integer `Fold` that `FoldSet` lowers to (`lower/fold.rs`): no
//! partial sum can overflow before the total does. The fold visits the
//! elements in TLC's order (`CHOOSE y \in T : TRUE`), so `G + S2(T \ {x})`
//! matches addend evaluation order directly and `S2(T \ {x}) + G` (when `G`
//! creates no strings) produces the same values and delegates any error back
//! to the interpreter.

use tlx_base::hash::FxSet;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefId, DefKind, ExprKind as H, LocalId, OpRef};

use super::*;

/// Maximum HIR nodes inspected while checking addend stability (bounds
/// repeated thunk/operator expansions in addition to `seen_defs` DAG sharing).
const STABILITY_BUDGET: usize = 4_096;

#[derive(Clone, Copy)]
struct AddendCtx {
    p: LocalId,
    d: DefId,
    x_def: DefId,
    rec_first: bool,
}

/// Per-environment traversal state sharing one cumulative node budget across
/// thunk/operator expansions.
struct StabilityWalk<'a> {
    bound: Vec<LocalId>,
    seen_defs: FxSet<DefId>,
    budget: &'a mut usize,
}

impl<'a> StabilityWalk<'a> {
    fn new(bound: Vec<LocalId>, budget: &'a mut usize) -> Self {
        Self { bound, seen_defs: FxSet::default(), budget }
    }
}

impl Lowerer<'_> {
    /// The application `d(arg)` of a structural set sum, lowered to a `Fold`
    /// over the encoded set `arg`; `None` keeps the general path.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn set_rec_call(
        &mut self,
        d: DefId,
        params: &[LocalId],
        body: &hir::Expr,
        base: &LEnv,
        args: &[hir::Expr],
        env: &LEnv,
        st: &St,
        into: Option<ShapeId>,
    ) -> Option<Expr> {
        // A primed context reads `x` through the prime, not the LET cache.
        if into.is_some() || self.primed || !self.ip.is_recursive(d) || self.ip.is_action_level(d) || self.calls.compiling(d) {
            return None;
        }
        let ([p], [arg]) = (params, args) else { return None };
        if self.ip.prog.locals[p.idx()].arity > 0 {
            return None;
        }
        // Only the standard operators: the lowerer never specializes an
        // overridden builtin (`lower/typed.rs`).
        if [B::Plus, B::SetMinus, B::Eq, B::Neq].into_iter().any(|op| self.ip.is_builtin_overridden(op)) {
            return None;
        }
        // Constant applications are unrolled and folded by the general path.
        if self.const_driven_call(args, env) {
            return None;
        }
        if self.hir_volatile(body, base, 0) || self.hir_volatile(arg, env, 0) {
            return None;
        }
        let (x_def, addend, rec_first) = match_set_sum(body, d, *p, &self.ip.prog)?;
        let ctx = AddendCtx { p: *p, d, x_def, rec_first };
        if !self.addend_stable(&addend, base, ctx) {
            return None;
        }
        let mark = self.frame.snapshot();
        let out = self.set_rec_attempt(x_def, &addend, base, arg, env, st);
        if out.is_none() {
            self.frame.restore(mark);
        }
        out
    }

    fn set_rec_attempt(&mut self, x_def: DefId, addend: &hir::Expr, base: &LEnv, arg: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let s = self.expr(arg, env, st);
        let s = self.set_operand(s);
        if self.is_ref(s.ty) || !matches!(self.shape_of(s.ty), Some(Shape::Set { .. })) {
            return None;
        }
        let (src, ety) = self.typed_iter_in(s, false);
        if !src.is_typed_source() {
            return None;
        }
        let t = self.iter_temp(ety, &src);
        // `x` is the element: bound where the LET cache of `x` is looked up.
        let env2 = base.bind(tlx_eval::env::let_cache_key(x_def), LBind::Ir(temp_ref(ety, t)));
        let g = self.expr(addend, &env2, st);
        let g = self.as_int(g).ok()?;
        let r = self.int_range(&g)?;
        if !fold::same_sign_sum((0, 0), r) {
            return None;
        }
        Some(Expr::new(Ty::Int, ExprKind::Fold { product: false, bind: t, set: src, body: g }))
    }

    /// Whether `addend` (evaluated in `base`, transitively through nested and
    /// enclosing `LET` definitions, local function bounds, and referenced
    /// `LEnv` thunks/operators) is independent of `p` and `d`, pure
    /// (non-volatile), non-action-level (so a thunk or operator argument
    /// cannot shift state or bypass the `LET` cache of `x_def`), and — when
    /// `rec_first` is true (`d(T \ {x}) + addend`) — creates no strings.
    fn addend_stable(&self, addend: &hir::Expr, base: &LEnv, ctx: AddendCtx) -> bool {
        let mut budget = STABILITY_BUDGET;
        self.addend_stable_with_budget(addend, base, ctx, &mut budget)
    }

    fn addend_stable_with_budget(&self, addend: &hir::Expr, base: &LEnv, ctx: AddendCtx, budget: &mut usize) -> bool {
        let mut walk = StabilityWalk::new(Vec::new(), budget);
        self.addend_stable_in(addend, base, ctx, 0, &mut walk)
    }

    fn addend_stable_in(&self, e: &hir::Expr, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        if depth > 8 || mentions(&self.ip.prog, e, ctx.p, ctx.d) || self.hir_volatile(e, env, 0) {
            return false;
        }
        if ctx.rec_first && self.expr_makes_strings(e, env) {
            return false;
        }
        self.addend_node_stable(e, env, ctx, depth, walk)
    }

    fn addend_node_stable(&self, e: &hir::Expr, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        let Some(next) = walk.budget.checked_sub(1) else {
            return false;
        };
        *walk.budget = next;
        match &*e.kind {
            H::Builtin { op, .. } | H::Apply { op: OpRef::Builtin(op), .. } | H::OpArg(OpRef::Builtin(op))
                if !self.builtin_stable(*op, ctx.rec_first) =>
            {
                return false;
            }
            H::BoxAction { .. } | H::AngleAction { .. } | H::Fairness { .. } | H::TemporalQuant { .. } => return false,
            H::Local(l) if !walk.bound.contains(l) => {
                if *l == ctx.p {
                    return false;
                }
                match env.lookup(*l, &self.ip.prog) {
                    None | Some(LBind::Ir(_)) => {}
                    Some(LBind::Thunk(te, tenv)) => {
                        let mut inner = StabilityWalk::new(Vec::new(), walk.budget);
                        if !self.addend_stable_in(&te, &tenv, ctx, depth + 1, &mut inner) {
                            return false;
                        }
                    }
                    Some(LBind::Op(_)) => return false,
                }
            }
            H::Apply { op: OpRef::Param(l), .. } | H::OpArg(OpRef::Param(l)) if !walk.bound.contains(l) => {
                let Some(LBind::Op(op)) = env.lookup(*l, &self.ip.prog) else {
                    return false;
                };
                if !self.op_arg_stable(&op, env, ctx, depth + 1, walk) {
                    return false;
                }
            }
            H::Apply { op: OpRef::Def(fd), .. } | H::OpArg(OpRef::Def(fd)) => {
                if !self.def_ref_stable(*fd, env, ctx, depth, walk) {
                    return false;
                }
            }
            H::Apply { op: OpRef::Const(c), .. } | H::OpArg(OpRef::Const(c)) => {
                if !self.const_op_stable(*c, env, ctx, depth, walk) {
                    return false;
                }
            }
            H::Let { defs, body } => {
                for &ld in defs {
                    if !self.let_def_stable(ld, env, ctx, depth, walk) {
                        return false;
                    }
                }
                return self.addend_node_stable(body, env, ctx, depth, walk);
            }
            _ => {}
        }
        let mut bound = std::mem::take(&mut walk.bound);
        let ok = tlx_sema::visit::for_each_scoped_child(e, &mut bound, &mut |c, bp| {
            walk.bound = std::mem::take(bp);
            let res = self.addend_node_stable(c, env, ctx, depth, walk);
            *bp = std::mem::take(&mut walk.bound);
            res
        });
        walk.bound = bound;
        ok
    }

    fn let_def_stable(&self, ld: DefId, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        if ld == ctx.d || self.ip.is_action_level(ld) || self.def_volatile(ld) {
            return false;
        }
        // Retain completed defs in `seen_defs` for the current `env` so a
        // shared flat-LET DAG (`v1` referencing `v0` twice, ..., `v30`) visits
        // each definition at most once instead of exponentially. Any `false`
        // short-circuits the whole check, so `seen_defs` never caches a failed
        // definition as valid.
        if !walk.seen_defs.insert(ld) {
            return true;
        }
        let def = &self.ip.prog.defs[ld.idx()];
        let mark = walk.bound.len();
        walk.bound.extend_from_slice(&def.params);
        let ok = match &def.kind {
            DefKind::Op(body) => self.addend_node_stable(body, env, ctx, depth, walk),
            DefKind::Fn { bounds, body } => {
                let mut ok = true;
                for b in bounds {
                    if !self.addend_node_stable(&b.set, env, ctx, depth, walk) {
                        ok = false;
                        break;
                    }
                    walk.bound.extend_from_slice(b.vars.locals());
                }
                ok && self.addend_node_stable(body, env, ctx, depth, walk)
            }
            DefKind::Pending => false,
        };
        walk.bound.truncate(mark);
        ok
    }

    fn def_ref_stable(&self, fd: DefId, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        let rfd = self.ip.redirect_def(fd);
        if rfd == ctx.x_def {
            return true;
        }
        if rfd == ctx.d || self.ip.is_action_level(rfd) || self.def_volatile(rfd) {
            return false;
        }
        if ctx.rec_first && self.strings.applied(rfd) {
            return false;
        }
        if self.ip.prog.def_is_let(rfd) {
            // A 0-ary outer LET already hoisted to an IR temp in `env` does not
            // re-evaluate its body inside the fold.
            if matches!(env.lookup(tlx_eval::env::let_cache_key(rfd), &self.ip.prog), Some(LBind::Ir(_))) {
                return true;
            }
            return self.let_def_stable(rfd, env, ctx, depth, walk);
        }
        true
    }

    fn builtin_stable(&self, b: B, rec_first: bool) -> bool {
        self.ip.constant_level_builtin(b) && !(rec_first && tlx_eval::strings::makes_strings(b))
    }

    fn const_op_stable(&self, c: tlx_sema::hir::ConstId, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        match self.ip.const_op_ref(c) {
            Some(OpRef::Def(fd)) => self.def_ref_stable(fd, env, ctx, depth, walk),
            Some(OpRef::Builtin(b)) => self.builtin_stable(b, ctx.rec_first),
            _ => false,
        }
    }

    fn op_arg_stable(&self, op: &LOp, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        if depth > 8 {
            return false;
        }
        match op {
            LOp::Ref(OpRef::Def(fd)) => self.def_ref_stable(*fd, env, ctx, depth, walk),
            LOp::Ref(OpRef::Const(c)) => self.const_op_stable(*c, env, ctx, depth, walk),
            LOp::Ref(OpRef::Builtin(b)) => self.builtin_stable(*b, ctx.rec_first),
            LOp::Ref(OpRef::Param(_)) => false,
            LOp::Lambda(params, body, lenv) => {
                let mut inner = StabilityWalk::new(params.to_vec(), walk.budget);
                self.addend_stable_in(body, lenv, ctx, depth, &mut inner)
            }
        }
    }
}

/// `IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN G + d(T \ {x})`
/// (or `d(T \ {x}) + G`, or the test negated with the branches swapped):
/// returns `(x_def, addend, rec_first)` when `addend` reads `T` only through
/// `x` and does not refer to `d` (including inside nested `LET` definitions
/// and local function bounds).
fn match_set_sum(body: &hir::Expr, d: DefId, p: LocalId, prog: &tlx_sema::Program) -> Option<(DefId, hir::Expr, bool)> {
    let H::If { cond, then, els } = &*body.kind else { return None };
    let (zero, step) = match empty_set_test(cond, p)? {
        true => (then, els),
        false => (els, then),
    };
    if !matches!(&*zero.kind, H::Num(0)) {
        return None;
    }
    let H::Let { defs, body: step } = &*step.kind else { return None };
    let [x_def] = defs.as_slice() else { return None };
    let xd = &prog.defs[x_def.idx()];
    if !xd.params.is_empty() {
        return None;
    }
    let DefKind::Op(choose) = &xd.kind else { return None };
    let H::Choose { vars: hir::BoundVars::Many(vs), set: Some(set), body: pred } = &*choose.kind else { return None };
    if vs.len() != 1 || !is_param(set, p) || !matches!(&*pred.kind, H::Bool(true)) {
        return None;
    }
    let H::Builtin { op: B::Plus, args } = &*step.kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    let (addend, rec_first) = if is_step_call(b, d, p, *x_def) {
        (a, false)
    } else if is_step_call(a, d, p, *x_def) {
        (b, true)
    } else {
        return None;
    };
    (!mentions(prog, addend, p, d)).then(|| (*x_def, addend.clone(), rec_first))
}

/// `Some(true)` for `T = {}` / `{} = T`, `Some(false)` for `T # {}` / `{} # T`.
fn empty_set_test(e: &hir::Expr, p: LocalId) -> Option<bool> {
    let H::Builtin { op, args } = &*e.kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    let empty = |x: &hir::Expr| matches!(&*x.kind, H::SetEnum(es) if es.is_empty());
    if !(is_param(a, p) && empty(b) || is_param(b, p) && empty(a)) {
        return None;
    }
    match op {
        B::Eq => Some(true),
        B::Neq => Some(false),
        _ => None,
    }
}

/// Whether `e` is `d(T \ {x})`.
fn is_step_call(e: &hir::Expr, d: DefId, p: LocalId, x_def: DefId) -> bool {
    let H::Apply { op: OpRef::Def(f), args } = &*e.kind else { return false };
    let [arg] = args.as_slice() else { return false };
    let H::Builtin { op: B::SetMinus, args: sm } = &*arg.kind else { return false };
    let [t, single] = sm.as_slice() else { return false };
    let H::SetEnum(es) = &*single.kind else { return false };
    *f == d
        && is_param(t, p)
        && matches!(es.as_slice(), [x] if matches!(&*x.kind, H::Apply { op: OpRef::Def(xd), args } if *xd == x_def && args.is_empty()))
}

fn is_param(e: &hir::Expr, p: LocalId) -> bool {
    matches!(&*e.kind, H::Local(l) if *l == p)
}

/// Whether `e` (including nested `LET` definitions and local function bounds)
/// reads parameter `p` or refers to definition `d`.
fn mentions(prog: &tlx_sema::Program, e: &hir::Expr, p: LocalId, d: DefId) -> bool {
    tlx_sema::visit::local_uses(prog, e, p) > 0 || tlx_sema::visit::def_calls(prog, e, d) > 0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn flat_let_diamond_source(levels: usize, leaf: &str) -> String {
        let mut defs = format!("v0 == {leaf}");
        for i in 1..=levels {
            let prev = i - 1;
            defs.push_str(&format!("\n                         v{i} == IF v{prev} > 0 THEN v{prev} ELSE 0"));
        }
        tlx_testkit::module(
            "FlatLetDiamond",
            &format!(
                r#"EXTENDS Integers, FiniteSets
CONSTANT P
VARIABLE on
W == [p \in P |-> 2]
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {{}} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET {defs}
                          IN v{levels}) + S2(T \ {{x}})
    IN S2(S)
Init == on = {{}}
Next == \E p \in P : on' = on \cup {{p}}
Inv == Sum(on, W) >= 0
"#
            ),
        )
    }

    #[test]
    fn shared_flat_let_diamond_visits_linearly_and_respects_budget() {
        let cfg = "CONSTANT P = {a}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        let src = flat_let_diamond_source(30, "f[x]");
        let model = tlx_testkit::spec::load(&src, cfg);
        let lowerer = Lowerer::with_typing(&model.ip, crate::types::Typing::new(Arc::new(tlx_layout::Layout::new(vec![Shape::Dyn]))));
        let (s2_idx, s2_def) = model.ip.prog.defs.iter().enumerate().find(|(_, d)| &*d.name == "S2").expect("S2 def");
        let s2_id = DefId(s2_idx as u32);
        let p = s2_def.params[0];
        let DefKind::Op(body) = &s2_def.kind else { panic!("S2 op") };
        let (x_def, addend, rec_first) = match_set_sum(body, s2_id, p, &model.ip.prog).expect("matches set sum");
        let ctx = AddendCtx { p, d: s2_id, x_def, rec_first };
        let env = LEnv::new(Env::default());

        let mut budget = STABILITY_BUDGET;
        assert!(lowerer.addend_stable_with_budget(&addend, &env, ctx, &mut budget), "30-level flat LET diamond should be stable");
        let visits = STABILITY_BUDGET - budget;
        assert!(visits < 512, "expected linear visit bound on 30-level flat LET diamond, got {visits}");

        // Exhausting a tight shared budget declines the fold cleanly.
        let mut tight = 10;
        assert!(!lowerer.addend_stable_with_budget(&addend, &env, ctx, &mut tight));
        assert_eq!(tight, 0);
    }

    #[test]
    fn shared_flat_let_diamond_with_action_leaf_rejects_within_linear_bound() {
        let cfg = "CONSTANT P = {a}\nINIT Init\nNEXT Next\n";
        let mut defs = String::from("v0 == f[x] + (IF on' = on THEN 1 ELSE 0)");
        for i in 1..=30 {
            let prev = i - 1;
            defs.push_str(&format!("\n                         v{i} == IF v{prev} > 0 THEN v{prev} ELSE 0"));
        }
        let src = tlx_testkit::module(
            "FlatLetDiamondActionLeaf",
            &format!(
                r#"EXTENDS Integers, FiniteSets
CONSTANT P
VARIABLE on
W == [p \in P |-> 2]
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {{}} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET {defs}
                          IN v30) + S2(T \ {{x}})
    IN S2(S)
Init == on = {{}}
Next == \E p \in P : on' = on \cup {{p}} /\ Sum(on, W) >= 0
"#
            ),
        );
        let model = tlx_testkit::spec::load(&src, cfg);
        let lowerer = Lowerer::with_typing(&model.ip, crate::types::Typing::new(Arc::new(tlx_layout::Layout::new(vec![Shape::Dyn]))));
        let (s2_idx, s2_def) = model.ip.prog.defs.iter().enumerate().find(|(_, d)| &*d.name == "S2").expect("S2 def");
        let s2_id = DefId(s2_idx as u32);
        let p = s2_def.params[0];
        let DefKind::Op(body) = &s2_def.kind else { panic!("S2 op") };
        let (x_def, addend, rec_first) = match_set_sum(body, s2_id, p, &model.ip.prog).expect("matches set sum");
        let ctx = AddendCtx { p, d: s2_id, x_def, rec_first };
        let env = LEnv::new(Env::default());

        let mut budget = STABILITY_BUDGET;
        assert!(!lowerer.addend_stable_with_budget(&addend, &env, ctx, &mut budget));
        let visits = STABILITY_BUDGET - budget;
        assert!(visits < 512, "expected linear rejection bound, got {visits}");
    }
}
