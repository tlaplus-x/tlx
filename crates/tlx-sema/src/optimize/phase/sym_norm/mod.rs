//! Unified HIR normalizer for symmetry lowering and totality analysis.
//!
//! Consolidates the three symmetry normalizer modes under a single engine:
//! - [`SymNormalizer::new`] / [`SymNormalizer::with_config`] (`NormMode::Standard`):
//!   substitutes `@` eagerly in `EXCEPT`, packs multi-arg function/index tuples,
//!   desugars `CASE ... OTHER` to right-nested `IF`, and splits provably-arity-safe
//!   tuple binders (used by `domain` and public domain queries).
//! - [`SymNormalizer::for_equiv_with_config`] (`NormMode::Equiv`):
//!   preserves `EXCEPT` and `@` intact with lexical scope IDs for sequential
//!   `letBind` lowering, normalizes `SelectSeq` predicate arguments to unary
//!   `LAMBDA`s, and preserves `CASE` and tuple binders (used by `equiv_sym` and
//!   `sym_totality`).
//! - [`SymNormalizer::for_choose_with_config`] (`NormMode::Choose`):
//!   substitutes `@` eagerly in `EXCEPT` and lowers commutative-associative
//!   recursive `CHOOSE` integer set-sum folds to explicit `fold_vars` markers
//!   (used by `choose_sym`).
//!
//! All modes enforce `Enumerator::target` / `Enumerator::unchanged` assignment
//! preservation via [`block_non_target`] and [`block_unchanged_tuple`].

mod enabled;
mod folds;
mod helpers;
mod rec;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config};

use crate::{
    builtins::{Builtin as B, Effect},
    hir::*,
    visit, Program,
};

pub(in crate::optimize::phase) use folds::{classify_ac_op, is_chooses_first_lambda, AcOpKind};
pub use folds::{classify_ac_op_body, match_rec_fold_let};
pub(in crate::optimize) use helpers::block_non_target;
pub(in crate::optimize::phase) use helpers::{
    block_unchanged_tuple, desugar_except_at, exact_tuple_arity, lookup_resolved_root, opaque_recursive_def_vars,
};
use rec::ActiveRec;
pub(in crate::optimize::phase) use rec::RecOpKind;

use super::{CfgOverrideResolver, ConstSubstTarget};
use helpers::{expr_contains_at, is_infallible_path, paths_disjoint, strict_call_preserves_args};

#[derive(Clone, Copy, PartialEq, Eq)]
enum NormMode {
    Standard,
    Equiv,
    Choose,
    Erasure,
    Phase,
    Threshold,
}

#[derive(Clone)]
pub(super) enum OpBinding {
    Ref(OpRef),
    Lambda { params: Vec<LocalId>, body: Expr, env: EnvMap, op_env: HashMap<LocalId, OpBinding>, lex_at: Option<usize> },
}

pub(super) type EnvMap = HashMap<LocalId, (Expr, Option<usize>)>;

/// Bounded, semantics-preserving HIR normalizer shared across `equiv_sym`,
/// `choose_sym`, `domain`, and `sym_totality`.
pub struct SymNormalizer<'a> {
    pub(super) program: &'a Program,
    mode: NormMode,
    pub(super) stack: Vec<DefId>,
    overrides: CfgOverrideResolver<'a>,
    remaining: usize,
    pub(crate) local: u32,
    at_stack: Vec<(Expr, bool)>,
    next_except_id: usize,
    pub(super) let_at: HashMap<DefId, Option<usize>>,
    pub(super) let_vals: HashMap<DefId, Expr>,
    in_enabled: bool,
    /// Synthetic bound `LocalId`s of lowered recursive `CHOOSE` sum folds
    /// (`NormMode::Choose`), mapped to optional domain supersets from `[S \in SUBSET D]`.
    pub(crate) fold_vars: HashMap<LocalId, Option<Expr>>,
    /// Recognized bounded finite `RECURSIVE` operators normalized in `NormMode::Equiv`.
    pub(in crate::optimize::phase) rec_ops: HashMap<DefId, RecOpKind>,
    /// Active first-order `RECURSIVE` anchors currently being normalized in `NormMode::Equiv`.
    active_rec: Vec<ActiveRec>,
    /// Validated 0-ary `Int`-scalarset source definitions rewritten to `CfgLiteral` sets.
    int_def_lits: HashMap<DefId, Arc<CfgValue>>,
    /// Cached recursion check for `NormMode::Erasure`.
    recursive_cache: HashMap<DefId, bool>,
    /// Transitive state-variable reads of opaque recursive definitions kept unexpanded
    /// in `NormMode::Erasure` / `NormMode::Threshold`.
    opaque_vars_cache: HashMap<DefId, Option<BTreeSet<VarId>>>,
}

impl<'a> SymNormalizer<'a> {
    pub fn new(program: &'a Program) -> Self {
        Self::with_mode(program, None, NormMode::Standard)
    }

    /// Create a normalizer that also resolves `CONSTANT C <- Def` substitutions
    /// from `cfg` when `Def` is a root definition with no module qualifier.
    pub fn with_config(program: &'a Program, cfg: &'a Config) -> Self {
        Self::with_mode(program, Some(cfg), NormMode::Standard)
    }

    /// Create a normalizer in `equiv_sym` / `sym_totality` mode with `CONSTANT C <- Def` expansion.
    pub(in crate::optimize::phase) fn for_equiv_with_config(program: &'a Program, cfg: &'a Config) -> Self {
        Self::with_mode(program, Some(cfg), NormMode::Equiv)
    }

    /// Create a normalizer in `choose_sym` mode (substituting `@` in `EXCEPT`
    /// and recognizing recursive `CHOOSE` integer set-sum folds).
    pub(in crate::optimize::phase) fn for_choose_with_config(program: &'a Program, cfg: &'a Config) -> Self {
        Self::with_mode(program, Some(cfg), NormMode::Choose)
    }

    /// Create a normalizer for `ErasureRule`: supports higher-order lambdas,
    /// keeps pure lexically closed `RECURSIVE` helpers opaque while recording
    /// their transitive state reads in [`Self::opaque_vars_cache`], substitutes
    /// `@` sequentially in `EXCEPT`, and allows `Effect::Output` (`Print`/`PrintT`)
    /// in retained action/observation formulas.
    pub(in crate::optimize::phase) fn for_erasure_with_config(program: &'a Program, cfg: &'a Config) -> Self {
        Self::with_mode(program, Some(cfg), NormMode::Erasure)
    }

    /// Create a normalizer for general state projections (`phase`, `age`,
    /// `history`, `sequence`, `ordered`, `confluence`): pure call-by-name
    /// expansion without target-blocking wrappers or higher-order lambdas.
    pub(in crate::optimize::phase) fn for_phase_with_config(program: &'a Program, cfg: &'a Config) -> Self {
        Self::with_mode(program, Some(cfg), NormMode::Phase)
    }

    /// Create a normalizer for threshold-counter saturation: like
    /// [`Self::for_phase_with_config`], additionally expanding `InstVar` outside
    /// `ENABLED`, keeping lexically closed pure `RECURSIVE` helpers opaque, and
    /// rebasing sequential `@` updates in `EXCEPT`.
    pub(in crate::optimize::phase) fn for_threshold_with_config(program: &'a Program, cfg: &'a Config) -> Self {
        Self::with_mode(program, Some(cfg), NormMode::Threshold)
    }

    pub(in crate::optimize::phase) fn opaque_vars_cache(&self) -> &HashMap<DefId, Option<BTreeSet<VarId>>> {
        &self.opaque_vars_cache
    }

    pub(in crate::optimize::phase) fn opaque_vars_cache_mut(&mut self) -> &mut HashMap<DefId, Option<BTreeSet<VarId>>> {
        &mut self.opaque_vars_cache
    }

    fn blocks_targets(&self) -> bool {
        !matches!(self.mode, NormMode::Phase | NormMode::Threshold)
    }

    fn is_recursive_def(&mut self, id: DefId) -> bool {
        *self.recursive_cache.entry(id).or_insert_with(|| super::def_is_recursive(self.program, id))
    }

    fn effect_allowed(&self, effect: Effect) -> bool {
        match self.mode {
            NormMode::Erasure => matches!(effect, Effect::Pure | Effect::Output),
            _ => effect == Effect::Pure,
        }
    }

    fn with_mode(program: &'a Program, cfg: Option<&'a Config>, mode: NormMode) -> Self {
        let remaining = match mode {
            NormMode::Erasure => 400_000,
            NormMode::Equiv => 150_000,
            NormMode::Standard | NormMode::Choose | NormMode::Phase | NormMode::Threshold => 100_000,
        };
        Self {
            program,
            mode,
            stack: Vec::new(),
            overrides: CfgOverrideResolver::new(program, cfg),
            remaining,
            local: program.locals.len() as u32,
            at_stack: Vec::new(),
            next_except_id: 0,
            let_at: HashMap::new(),
            let_vals: HashMap::new(),
            in_enabled: false,
            fold_vars: HashMap::new(),
            rec_ops: HashMap::new(),
            active_rec: Vec::new(),
            int_def_lits: HashMap::new(),
            recursive_cache: HashMap::new(),
            opaque_vars_cache: HashMap::new(),
        }
    }

    /// Validate any `SymGroupKind::Int` groups backed by a 0-ary root-module
    /// constant definition (`source_def`) and install their exact `CfgLiteral`
    /// set rewrites. Fails closed (`None`) unless every `source_def` resolves
    /// to a non-overridden 0-ary `DefKind::Op` whose normalized body evaluates
    /// as a closed integer set to the exact `g.int_key_set`.
    pub(in crate::optimize::phase) fn install_int_source_defs(
        &mut self,
        groups: &[super::equiv_sym::GroupInfo],
        const_bindings: &BTreeMap<ConstId, &CfgValue>,
        oracle: Option<&dyn super::equiv_sym::ConstOracle>,
    ) -> Option<()> {
        let mut pending: HashMap<DefId, Arc<CfgValue>> = HashMap::new();
        let resolve_const = |cid: ConstId| const_bindings.get(&cid).copied();
        let empty_moved = super::equiv_sym::MovedKeys::default();
        for g in groups {
            let Some(def_name) = &g.source_def else { continue };
            if g.kind != super::SymGroupKind::Int {
                return None;
            }
            let Some(RootSymbol::Def(root_id)) = self.program.lookup_resolved_root(def_name) else {
                return None;
            };
            let lit = Arc::new(CfgValue::Set(g.int_keys.iter().map(|&k| CfgValue::Int(i64::from(k))).collect()));
            let check_copy = |norm: &mut Self, id: DefId| -> Option<bool> {
                if norm.program.def_is_let(id) || norm.overrides.replaces_body(id) {
                    return Some(false);
                }
                let d = &norm.program.defs[id.idx()];
                if !d.params.is_empty() || d.builtin.is_some() || !matches!(d.kind, DefKind::Op(_)) {
                    return Some(false);
                }
                let call = Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: Vec::new() }, d.span);
                let expanded = norm.normalize(&call)?;
                let val = super::equiv_sym::const_eval::eval_closed_const(&[], &empty_moved, &resolve_const, oracle, &expanded)?;
                let super::equiv_sym::const_eval::ConstVal::Set(es) = val else {
                    return Some(false);
                };
                let mut ints = BTreeSet::new();
                for item in es {
                    let super::equiv_sym::const_eval::ConstVal::Atom(super::equiv_sym::AtomKey::Int(n)) = item else {
                        return Some(false);
                    };
                    let Ok(k) = i32::try_from(n) else { return Some(false) };
                    ints.insert(k);
                }
                Some(ints == g.int_key_set)
            };
            if check_copy(self, root_id) != Some(true) {
                return None;
            }
            pending.insert(root_id, lit.clone());
            for copy_id in self.program.resolved_def_copies(root_id)? {
                if copy_id != root_id && check_copy(self, copy_id) == Some(true) {
                    pending.insert(copy_id, lit.clone());
                }
            }
        }
        self.int_def_lits.extend(pending);
        Some(())
    }

    /// Normalize a root expression without eliminating `ENABLED` (safe for `Init`
    /// and constant contexts where no complete current state `s0` is guaranteed).
    /// Returns `None` on unsupported constructs or budget/depth exhaustion.
    pub fn normalize(&mut self, e: &Expr) -> Option<Expr> {
        self.expand(e, &HashMap::new(), &HashMap::new(), None, None, 0)
    }

    /// Normalize a root expression evaluated against a complete current state `s0`
    /// (`Next`, invariants, state/action constraints, init/action properties).
    /// After full operator/`LET`/`LAMBDA` expansion, eliminates deterministic
    /// `ENABLED A` nodes occurring outside primed/subscript/composed contexts.
    pub(in crate::optimize::phase) fn normalize_with_current_state(&mut self, e: &Expr) -> Option<Expr> {
        let expanded = self.expand(e, &HashMap::new(), &HashMap::new(), None, None, 0)?;
        if matches!(self.mode, NormMode::Equiv | NormMode::Choose) {
            Some(enabled::eliminate_deterministic_enabled(&expanded))
        } else {
            Some(expanded)
        }
    }

    pub(in crate::optimize::phase) fn attach_const_subst(&self, cert: super::OpenCert) -> Option<String> {
        self.overrides.attach_const_subst(
            cert,
            |cid| self.expand_declared_const_subst(cid),
            |module, name, args| self.expand_declared_override(module, name, args),
        )
    }

    /// Re-derive an applied `.cfg` override from the configuration alone, for
    /// the certificate's binding obligation.
    pub(in crate::optimize::phase) fn expand_declared_override(&self, module: Option<&str>, name: &str, args: &[Expr]) -> Option<String> {
        let cfg = self.overrides.cfg()?;
        CfgOverrideResolver::expand_declared_override(self.program, cfg, module, name, args, |target, args| {
            let mut fresh = Self::with_mode(self.program, Some(cfg), self.mode);
            fresh.int_def_lits = self.int_def_lits.clone();
            fresh.local = super::next_fresh_local(self.program, args);
            let span = self.program.defs[target.idx()].span;
            fresh.apply_def(target, args, &HashMap::new(), &HashMap::new(), None, None, span, 1)
        })
    }

    pub(in crate::optimize::phase) fn expand_declared_const_subst(&self, c: ConstId) -> Option<String> {
        let cfg = self.overrides.cfg()?;
        CfgOverrideResolver::expand_declared_const_subst(
            self.program,
            cfg,
            c,
            |seen, op, span| {
                let mut fresh = Self::with_mode(self.program, Some(cfg), self.mode);
                fresh.int_def_lits = self.int_def_lits.clone();
                fresh.overrides.extend_const_stack(seen);
                fresh.expand_apply(OpRef::Builtin(op), &[], &HashMap::new(), &HashMap::new(), None, None, span, 1)
            },
            |seen, id| {
                let d = &self.program.defs[id.idx()];
                let mut fresh = Self::with_mode(self.program, Some(cfg), self.mode);
                fresh.int_def_lits = self.int_def_lits.clone();
                fresh.overrides.extend_const_stack(seen);
                let res = fresh.apply_def(id, &[], &HashMap::new(), &HashMap::new(), None, None, d.span, 1);
                if fresh.blocks_targets() {
                    res.map(block_non_target)
                } else {
                    res
                }
            },
        )
    }

    fn with_guard<R>(&mut self, undo: impl FnOnce(&mut Self), f: impl FnOnce(&mut Self) -> R) -> R {
        struct Guard<'n, 'a, F: FnOnce(&mut SymNormalizer<'a>)> {
            norm: &'n mut SymNormalizer<'a>,
            undo: Option<F>,
        }
        impl<'a, F: FnOnce(&mut SymNormalizer<'a>)> Drop for Guard<'_, 'a, F> {
            fn drop(&mut self) {
                if let Some(undo) = self.undo.take() {
                    undo(self.norm);
                }
            }
        }
        let guard = Guard { norm: self, undo: Some(undo) };
        f(guard.norm)
    }

    pub(super) fn with_stack_frame<R>(&mut self, id: DefId, f: impl FnOnce(&mut Self) -> R) -> R {
        self.stack.push(id);
        self.with_guard(
            |n| {
                n.stack.pop();
            },
            f,
        )
    }

    fn with_isolated_active_rec<R>(&mut self, rec: ActiveRec, f: impl FnOnce(&mut Self) -> R) -> (R, bool) {
        let saved_stack = std::mem::take(&mut self.stack);
        self.active_rec.push(rec);
        let mut saw = false;
        let res = self.with_guard(
            |n| {
                if let Some(a) = n.active_rec.pop() {
                    saw = a.saw_rec_call;
                }
                n.stack = saved_stack;
            },
            f,
        );
        (res, saw)
    }

    fn with_at_frame<R>(&mut self, old: Expr, f: impl FnOnce(&mut Self, usize) -> R) -> (R, bool) {
        let idx = self.at_stack.len();
        self.at_stack.push((old, false));
        let mut used = false;
        let res = self.with_guard(
            |n| {
                if let Some((_, u)) = n.at_stack.pop() {
                    used = u;
                }
            },
            |n| f(n, idx),
        );
        (res, used)
    }

    fn with_let_at<R>(&mut self, defs: &[DefId], lex_at: Option<usize>, f: impl FnOnce(&mut Self) -> R) -> R {
        let prev: Vec<_> = defs.iter().map(|&d| (d, self.let_at.insert(d, lex_at))).collect();
        self.with_guard(
            |n| {
                for (d, old) in prev.into_iter().rev() {
                    match old {
                        Some(v) => {
                            n.let_at.insert(d, v);
                        }
                        None => {
                            n.let_at.remove(&d);
                        }
                    }
                }
            },
            f,
        )
    }

    fn with_in_enabled<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let prev = std::mem::replace(&mut self.in_enabled, true);
        self.with_guard(|n| n.in_enabled = prev, f)
    }

    fn with_const_frame(&mut self, c: ConstId, f: impl FnOnce(&mut Self) -> Option<Expr>) -> Option<Expr> {
        if !self.overrides.push_const(c) {
            return None;
        }
        self.with_guard(|n| n.overrides.pop_const(), f)
    }

    pub(super) fn alloc_local(&mut self) -> LocalId {
        let id = LocalId(self.local);
        self.local += 1;
        id
    }

    fn bind(&mut self, vars: &BoundVars, env: &mut EnvMap, cur_except: Option<usize>, span: Span) -> BoundVars {
        let ids = vars
            .locals()
            .iter()
            .map(|old| {
                let id = self.alloc_local();
                env.insert(*old, (Expr::new(ExprKind::Local(id), span), cur_except));
                id
            })
            .collect();
        match vars {
            BoundVars::Many(_) => BoundVars::Many(ids),
            BoundVars::Tuple(_) => BoundVars::Tuple(ids),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_bounds(
        &mut self,
        bounds: &[Bound],
        env: &mut EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        allow_split_times: bool,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        depth: usize,
    ) -> Option<Vec<Bound>> {
        let mut out = Vec::with_capacity(bounds.len());
        for b in bounds {
            let set = self.expand(&b.set, env, op_env, cur_except, lex_at, depth)?;
            if self.mode != NormMode::Standard {
                let vars = self.bind(&b.vars, env, cur_except, b.set.span);
                out.push(Bound { vars, set });
                continue;
            }
            match &b.vars {
                BoundVars::Many(_) => {
                    let vars = self.bind(&b.vars, env, cur_except, b.set.span);
                    out.push(Bound { vars, set });
                }
                BoundVars::Tuple(ids) => {
                    if allow_split_times {
                        if let ExprKind::Builtin { op: B::Times, args } = &*set.kind {
                            if args.len() == ids.len() && ids.len() >= 2 {
                                for (old, part) in ids.iter().zip(args.iter()) {
                                    let fresh = self.alloc_local();
                                    env.insert(*old, (Expr::new(ExprKind::Local(fresh), part.span), cur_except));
                                    out.push(Bound { vars: BoundVars::Many(vec![fresh]), set: part.clone() });
                                }
                                continue;
                            }
                        }
                    }
                    if exact_tuple_arity(&set) == Some(ids.len()) {
                        let tuple_id = self.alloc_local();
                        let tuple_expr = Expr::new(ExprKind::Local(tuple_id), b.set.span);
                        for (idx, old) in ids.iter().enumerate() {
                            let proj = Expr::new(
                                ExprKind::FnApp {
                                    func: tuple_expr.clone(),
                                    args: vec![Expr::new(ExprKind::Num((idx + 1) as i128), b.set.span)],
                                },
                                b.set.span,
                            );
                            env.insert(*old, (proj, cur_except));
                        }
                        out.push(Bound { vars: BoundVars::Many(vec![tuple_id]), set });
                    } else {
                        let vars = self.bind(&b.vars, env, cur_except, b.set.span);
                        out.push(Bound { vars, set });
                    }
                }
            }
        }
        Some(out)
    }

    pub(super) fn eval_op_arg(
        &self,
        arg: &Expr,
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        lex_at: Option<usize>,
    ) -> Option<OpBinding> {
        match &*arg.kind {
            ExprKind::Lambda { params, body } => {
                Some(OpBinding::Lambda { params: params.clone(), body: body.clone(), env: env.clone(), op_env: op_env.clone(), lex_at })
            }
            ExprKind::OpArg(OpRef::Param(p)) => op_env.get(p).cloned(),
            ExprKind::OpArg(OpRef::Const(_)) if self.overrides.cfg().is_none() => None,
            ExprKind::OpArg(op_ref) => Some(OpBinding::Ref(*op_ref)),
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn bind_call_args(
        &mut self,
        params: &[LocalId],
        raw_args: &[Expr],
        caller_env: &EnvMap,
        caller_op_env: &HashMap<LocalId, OpBinding>,
        callee_env: &mut EnvMap,
        callee_op_env: &mut HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        depth: usize,
    ) -> Option<()> {
        if params.len() != raw_args.len() {
            return None;
        }
        for (&param, raw) in params.iter().zip(raw_args.iter()) {
            if self.program.locals[param.idx()].arity > 0 {
                let bound = self.eval_op_arg(raw, caller_env, caller_op_env, lex_at)?;
                callee_op_env.insert(param, bound);
            } else {
                let val = self.expand(raw, caller_env, caller_op_env, cur_except, lex_at, depth + 1)?;
                callee_env.insert(param, (val, cur_except));
            }
        }
        Some(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn expand(
        &mut self,
        e: &Expr,
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        depth: usize,
    ) -> Option<Expr> {
        if depth >= 128 || self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        let kind = match &*e.kind {
            ExprKind::Local(l) => {
                if let Some((subst, bound_except)) = env.get(l) {
                    if self.mode == NormMode::Equiv && cur_except != *bound_except && expr_contains_at(subst) {
                        return None;
                    }
                    return Some(subst.clone());
                }
                return Some(e.clone());
            }
            ExprKind::Const(c) => {
                if self.overrides.has_const_subst(*c) {
                    let res = self.with_const_frame(*c, |this| match this.overrides.const_subst_target(*c) {
                        Some(ConstSubstTarget::PureBuiltin(op, span)) => {
                            // A substituted builtin may itself be replaced by a
                            // definition override (`C <- Nat`, `Nat <- ...`).
                            this.expand_apply(OpRef::Builtin(op), &[], env, op_env, cur_except, lex_at, span, depth + 1)
                        }
                        Some(ConstSubstTarget::Def(def_id)) => {
                            let r = this.apply_def(def_id, &[], env, op_env, cur_except, lex_at, e.span, depth + 1);
                            if this.blocks_targets() {
                                r.map(block_non_target)
                            } else {
                                r
                            }
                        }
                        Some(ConstSubstTarget::Const(other)) => {
                            this.expand(&Expr::new(ExprKind::Const(other), e.span), env, op_env, cur_except, lex_at, depth + 1)
                        }
                        None => None,
                    })?;
                    return self.overrides.record_const_subst(*c, &res).then_some(res);
                }
                ExprKind::Const(*c)
            }
            ExprKind::InstVar { subst, .. } => {
                if !matches!(self.mode, NormMode::Standard | NormMode::Erasure | NormMode::Threshold) || self.in_enabled {
                    return None;
                }
                let res = self.expand(subst, env, op_env, cur_except, lex_at, depth + 1);
                return if self.blocks_targets() { res.map(block_non_target) } else { res };
            }
            ExprKind::At => {
                if self.mode == NormMode::Equiv {
                    if cur_except.is_none() || cur_except != lex_at {
                        return None;
                    }
                    ExprKind::At
                } else {
                    let idx = lex_at?;
                    let (expr, used) = self.at_stack.get_mut(idx)?;
                    *used = true;
                    return Some(expr.clone());
                }
            }
            ExprKind::Let { defs, body } => {
                let res = self.with_let_at(defs, lex_at, |this| this.expand(body, env, op_env, cur_except, lex_at, depth + 1));
                return if self.blocks_targets() { res.map(block_unchanged_tuple) } else { res };
            }
            ExprKind::Apply { op, args } => {
                return self.expand_apply(*op, args, env, op_env, cur_except, lex_at, e.span, depth + 1);
            }
            ExprKind::Builtin { op, args } if self.overrides.builtin_override(*op).is_some() => {
                let expanded: Vec<_> =
                    args.iter().map(|a| self.expand(a, env, op_env, cur_except, lex_at, depth + 1)).collect::<Option<_>>()?;
                let (lhs, target) = self.overrides.builtin_override(*op)?;
                let result = self.apply_def(target, &expanded, env, op_env, cur_except, lex_at, e.span, depth + 1)?;
                self.overrides.record_def_override(lhs, target, &expanded, &result)?;
                return Some(result);
            }
            ExprKind::Builtin { op, args } if matches!(self.mode, NormMode::Equiv | NormMode::Erasure) => {
                return self.apply_builtin(*op, args, env, op_env, cur_except, lex_at, e.span, depth);
            }
            ExprKind::Builtin { op: B::Enabled, args } => {
                return self.expand_enabled(args, env, op_env, cur_except, lex_at, e.span, depth);
            }
            ExprKind::OpArg(_) | ExprKind::Lambda { .. } | ExprKind::QuantUnbounded { .. } | ExprKind::TemporalQuant { .. } => {
                return None;
            }
            ExprKind::Quant { kind, bounds, body } => {
                let mut scope = env.clone();
                let bounds = self.expand_bounds(bounds, &mut scope, op_env, true, cur_except, lex_at, depth + 1)?;
                ExprKind::Quant { kind: *kind, bounds, body: self.expand(body, &scope, op_env, cur_except, lex_at, depth + 1)? }
            }
            ExprKind::FnConstruct { bounds, body } => {
                let mut scope = env.clone();
                let allow_split_times = bounds.len() == 1;
                let bounds = self.expand_bounds(bounds, &mut scope, op_env, allow_split_times, cur_except, lex_at, depth + 1)?;
                ExprKind::FnConstruct { bounds, body: self.expand(body, &scope, op_env, cur_except, lex_at, depth + 1)? }
            }
            ExprKind::SetMap { expr, bounds } => {
                let mut scope = env.clone();
                let bounds = self.expand_bounds(bounds, &mut scope, op_env, true, cur_except, lex_at, depth + 1)?;
                ExprKind::SetMap { expr: self.expand(expr, &scope, op_env, cur_except, lex_at, depth + 1)?, bounds }
            }
            ExprKind::SetFilter { bound, pred } => {
                let mut scope = env.clone();
                let mut bounds =
                    self.expand_bounds(std::slice::from_ref(bound), &mut scope, op_env, false, cur_except, lex_at, depth + 1)?;
                ExprKind::SetFilter { bound: bounds.remove(0), pred: self.expand(pred, &scope, op_env, cur_except, lex_at, depth + 1)? }
            }
            ExprKind::Choose { vars, set, body } => {
                let set = match set {
                    Some(s) => Some(self.expand(s, env, op_env, cur_except, lex_at, depth + 1)?),
                    None => None,
                };
                let mut scope = env.clone();
                let vars = match (self.mode, vars, set.as_ref()) {
                    (NormMode::Standard, BoundVars::Tuple(ids), Some(s)) if exact_tuple_arity(s) == Some(ids.len()) => {
                        let tuple_id = self.alloc_local();
                        let tuple_expr = Expr::new(ExprKind::Local(tuple_id), e.span);
                        for (idx, old) in ids.iter().enumerate() {
                            let proj = Expr::new(
                                ExprKind::FnApp {
                                    func: tuple_expr.clone(),
                                    args: vec![Expr::new(ExprKind::Num((idx + 1) as i128), e.span)],
                                },
                                e.span,
                            );
                            scope.insert(*old, (proj, cur_except));
                        }
                        BoundVars::Many(vec![tuple_id])
                    }
                    _ => self.bind(vars, &mut scope, cur_except, e.span),
                };
                ExprKind::Choose { vars, set, body: self.expand(body, &scope, op_env, cur_except, lex_at, depth + 1)? }
            }
            ExprKind::Case { arms, other } if self.mode == NormMode::Standard => {
                let expanded_arms: Vec<(Expr, Expr)> = arms
                    .iter()
                    .map(|(g, v)| {
                        Some((
                            self.expand(g, env, op_env, cur_except, lex_at, depth + 1)?,
                            self.expand(v, env, op_env, cur_except, lex_at, depth + 1)?,
                        ))
                    })
                    .collect::<Option<_>>()?;
                let expanded_other = match other {
                    Some(o) => Some(self.expand(o, env, op_env, cur_except, lex_at, depth + 1)?),
                    None => None,
                };
                if let Some(mut acc) = expanded_other {
                    for (cond, then) in expanded_arms.into_iter().rev() {
                        let span = cond.span;
                        acc = Expr::new(ExprKind::If { cond, then, els: acc }, span);
                    }
                    return Some(acc);
                }
                ExprKind::Case { arms: expanded_arms, other: None }
            }
            ExprKind::FnApp { func, args } => {
                if matches!(self.mode, NormMode::Choose | NormMode::Equiv | NormMode::Erasure) {
                    if let [target_raw] = args.as_slice() {
                        if let ExprKind::Apply { op: OpRef::Def(sum_id), args: fargs } = &*func.kind {
                            if fargs.is_empty() {
                                // A `.cfg` override replaces this definition; the
                                // fold recognizer only knows the shadowed body, so
                                // let the call flow through `apply_def`, which
                                // applies and records the configured replacement.
                                let overridden = self.overrides.replaces_body(*sum_id);
                                if !overridden {
                                    if let Some(folded) =
                                        self.try_expand_fn_fold(*sum_id, target_raw, env, op_env, cur_except, lex_at, e.span, depth)
                                    {
                                        return folded;
                                    }
                                }
                            }
                        }
                    }
                }
                let func = self.expand(func, env, op_env, cur_except, lex_at, depth + 1)?;
                let mut args: Vec<_> =
                    args.iter().map(|a| self.expand(a, env, op_env, cur_except, lex_at, depth + 1)).collect::<Option<_>>()?;
                if self.mode == NormMode::Standard && args.len() > 1 {
                    args = vec![Expr::new(ExprKind::Tuple(args), e.span)];
                }
                ExprKind::FnApp { func, args }
            }
            ExprKind::Except { base, updates } => {
                return self.expand_except(base, updates, env, op_env, cur_except, lex_at, e.span, depth);
            }
            _ => {
                let mut out = Expr::new((*e.kind).clone(), e.span);
                let mut valid = true;
                visit::children_mut(&mut out, &mut |c| match self.expand(c, env, op_env, cur_except, lex_at, depth + 1) {
                    Some(x) => *c = x,
                    None => valid = false,
                });
                if !valid {
                    return None;
                }
                (*out.kind).clone()
            }
        };
        if matches!(&kind, ExprKind::Builtin { op, .. } if !self.effect_allowed(op.metadata().effect)) {
            return None;
        }
        Some(Expr::new(kind, e.span))
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_except(
        &mut self,
        base: &Expr,
        updates: &[(Vec<ExceptKey>, Expr)],
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        let mut cur_base = self.expand(base, env, op_env, cur_except, lex_at, depth + 1)?;
        if self.mode == NormMode::Equiv {
            let mut out_updates = Vec::with_capacity(updates.len());
            for (path, rhs) in updates {
                let mut out_path = Vec::with_capacity(path.len());
                for key in path {
                    match key {
                        ExceptKey::Field(f) => out_path.push(ExceptKey::Field(f.clone())),
                        ExceptKey::Index(args) => {
                            let args = args
                                .iter()
                                .map(|a| self.expand(a, env, op_env, cur_except, lex_at, depth + 1))
                                .collect::<Option<Vec<_>>>()?;
                            out_path.push(ExceptKey::Index(args));
                        }
                    }
                }
                let eid = Some(self.next_except_id);
                self.next_except_id += 1;
                let rhs = self.expand(rhs, env, op_env, eid, eid, depth + 1)?;
                out_updates.push((out_path, rhs));
            }
            return Some(Expr::new(ExprKind::Except { base: cur_base, updates: out_updates }, span));
        }

        let build_old = |from: &Expr, ks: &[ExceptKey]| -> Expr {
            let mut old = from.clone();
            for key in ks {
                old = Expr::new(
                    match key {
                        ExceptKey::Field(field) => ExprKind::Field { record: old, field: field.clone() },
                        ExceptKey::Index(args) => ExprKind::FnApp { func: old, args: args.clone() },
                    },
                    span,
                );
            }
            old
        };
        let mut expanded: Vec<(Vec<ExceptKey>, Expr)> = Vec::new();
        for (path, rhs) in updates {
            let mut keys = Vec::with_capacity(path.len());
            for key in path {
                let key = match key {
                    ExceptKey::Field(field) => ExceptKey::Field(field.clone()),
                    ExceptKey::Index(args) => {
                        let mut ex: Vec<_> =
                            args.iter().map(|a| self.expand(a, env, op_env, cur_except, lex_at, depth + 1)).collect::<Option<_>>()?;
                        if self.mode == NormMode::Standard && ex.len() > 1 {
                            ex = vec![Expr::new(ExprKind::Tuple(ex), span)];
                        }
                        ExceptKey::Index(ex)
                    }
                };
                keys.push(key);
            }
            let old = build_old(&cur_base, &keys);
            let (rhs_res, at_used) =
                self.with_at_frame(old.clone(), |this, at_idx| this.expand(rhs, env, op_env, cur_except, Some(at_idx), depth + 1));
            let rhs = if at_used && expanded.iter().any(|(prior, _)| !paths_disjoint(prior, &keys)) {
                if !matches!(self.mode, NormMode::Erasure | NormMode::Threshold) {
                    return None;
                }
                cur_base = Expr::new(ExprKind::Except { base: cur_base, updates: std::mem::take(&mut expanded) }, span);
                let seq_old = build_old(&cur_base, &keys);
                let (seq_rhs, _) =
                    self.with_at_frame(seq_old, |this, seq_idx| this.expand(rhs, env, op_env, cur_except, Some(seq_idx), depth + 1));
                seq_rhs?
            } else {
                rhs_res?
            };
            if self.mode == NormMode::Standard {
                if let ExprKind::Except { base: inner_base, updates: inner_updates } = &*rhs.kind {
                    if !inner_updates.is_empty()
                        && super::expr_structurally_eq(inner_base, &old)
                        && expanded.iter().all(|(prior, _)| paths_disjoint(prior, &keys))
                        && inner_updates.iter().all(|(ip, _)| is_infallible_path(ip))
                    {
                        for (ip, iv) in inner_updates {
                            let mut full_path = keys.clone();
                            full_path.extend(ip.iter().cloned());
                            expanded.push((full_path, iv.clone()));
                        }
                        continue;
                    }
                }
            }
            expanded.push((keys, rhs));
        }
        Some(Expr::new(ExprKind::Except { base: cur_base, updates: expanded }, span))
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_apply(
        &mut self,
        op: OpRef,
        args: &[Expr],
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        match op {
            OpRef::Builtin(b) => {
                if let Some((lhs, target)) = self.overrides.builtin_override(b) {
                    let expanded_args =
                        args.iter().map(|a| self.expand(a, env, op_env, cur_except, lex_at, depth + 1)).collect::<Option<Vec<_>>>()?;
                    let result = self.apply_def(target, args, env, op_env, cur_except, lex_at, span, depth)?;
                    self.overrides.record_def_override(lhs, target, &expanded_args, &result)?;
                    return Some(result);
                }
                self.apply_builtin(b, args, env, op_env, cur_except, lex_at, span, depth)
            }
            OpRef::Def(id) => self.apply_def(id, args, env, op_env, cur_except, lex_at, span, depth),
            OpRef::Const(c) => {
                let (name, def_id) = self.overrides.resolve_param_const_override(c)?;
                let expanded_args =
                    args.iter().map(|a| self.expand(a, env, op_env, cur_except, lex_at, depth + 1)).collect::<Option<Vec<_>>>()?;
                let raw = self.apply_def(def_id, args, env, op_env, cur_except, lex_at, span, depth);
                let result = if self.blocks_targets() { raw.map(block_non_target) } else { raw }?;
                let target_name = self.program.defs[def_id.idx()].name.to_string();
                self.overrides.record_override(None, name, target_name, &expanded_args, &result)?;
                Some(result)
            }
            OpRef::Param(p) => {
                if matches!(self.mode, NormMode::Phase | NormMode::Threshold) {
                    return None;
                }
                match op_env.get(&p)?.clone() {
                    OpBinding::Ref(inner) => {
                        self.expand_apply(inner, args, env, op_env, cur_except, lex_at, span, depth).map(block_non_target)
                    }
                    OpBinding::Lambda { params, body, env: mut cap_env, op_env: mut cap_op_env, lex_at: lam_at } => {
                        self.bind_call_args(&params, args, env, op_env, &mut cap_env, &mut cap_op_env, cur_except, lex_at, depth)?;
                        self.expand(&body, &cap_env, &cap_op_env, cur_except, lam_at, depth + 1).map(block_non_target)
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_builtin(
        &mut self,
        op: B,
        args: &[Expr],
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        if !self.effect_allowed(op.metadata().effect) {
            return None;
        }
        if matches!(self.mode, NormMode::Equiv | NormMode::Erasure) {
            match (op, args) {
                (B::SelectSeq, [seq, pred]) => {
                    let seq = self.expand(seq, env, op_env, cur_except, lex_at, depth + 1)?;
                    let pred_lam = self.expand_op_arg_arity(pred, 1, true, env, op_env, cur_except, lex_at, span, depth + 1)?;
                    return Some(Expr::new(ExprKind::Builtin { op, args: vec![seq, pred_lam] }, span));
                }
                (B::BagOfAll, [f_arg, bag]) => {
                    let f_lam = self.expand_op_arg_arity(f_arg, 1, true, env, op_env, cur_except, lex_at, span, depth + 1)?;
                    let bag = self.expand(bag, env, op_env, cur_except, lex_at, depth + 1)?;
                    return Some(Expr::new(ExprKind::Builtin { op, args: vec![f_lam, bag] }, span));
                }
                (B::FoldSet | B::FoldFunction | B::FoldSeq | B::FoldLeft | B::FoldLeftDomain | B::FoldBag, [op_arg, base, coll]) => {
                    let op_lam = self.expand_op_arg_arity(op_arg, 2, true, env, op_env, cur_except, lex_at, span, depth + 1)?;
                    let base = self.expand(base, env, op_env, cur_except, lex_at, depth + 1)?;
                    let coll = self.expand(coll, env, op_env, cur_except, lex_at, depth + 1)?;
                    return Some(Expr::new(ExprKind::Builtin { op, args: vec![op_lam, base, coll] }, span));
                }
                (B::FoldRight | B::FoldRightDomain, [op_arg, seq, base]) => {
                    let op_lam = self.expand_op_arg_arity(op_arg, 2, true, env, op_env, cur_except, lex_at, span, depth + 1)?;
                    let seq = self.expand(seq, env, op_env, cur_except, lex_at, depth + 1)?;
                    let base = self.expand(base, env, op_env, cur_except, lex_at, depth + 1)?;
                    return Some(Expr::new(ExprKind::Builtin { op, args: vec![op_lam, seq, base] }, span));
                }
                (B::FoldFunctionOnSet, [op_arg, base, fun, indices]) => {
                    let op_lam = self.expand_op_arg_arity(op_arg, 2, true, env, op_env, cur_except, lex_at, span, depth + 1)?;
                    let base = self.expand(base, env, op_env, cur_except, lex_at, depth + 1)?;
                    let fun = self.expand(fun, env, op_env, cur_except, lex_at, depth + 1)?;
                    let indices = self.expand(indices, env, op_env, cur_except, lex_at, depth + 1)?;
                    return Some(Expr::new(ExprKind::Builtin { op, args: vec![op_lam, base, fun, indices] }, span));
                }
                (B::MapThenFoldSet, [op_arg, base, f_arg, choose_arg, set]) => {
                    let op_lam = self.expand_op_arg_arity(op_arg, 2, false, env, op_env, cur_except, lex_at, span, depth + 1)?;
                    let base = self.expand(base, env, op_env, cur_except, lex_at, depth + 1)?;
                    let f_lam = self.expand_op_arg_arity(f_arg, 1, false, env, op_env, cur_except, lex_at, span, depth + 1)?;
                    let choose_lam = self.expand_op_arg_arity(choose_arg, 1, false, env, op_env, cur_except, lex_at, span, depth + 1)?;
                    let set = self.expand(set, env, op_env, cur_except, lex_at, depth + 1)?;
                    return Some(Expr::new(ExprKind::Builtin { op, args: vec![op_lam, base, f_lam, choose_lam, set] }, span));
                }
                _ => {}
            }
        }
        if op == B::Enabled {
            return self.expand_enabled(args, env, op_env, cur_except, lex_at, span, depth);
        }
        let expanded: Option<Vec<_>> = args.iter().map(|a| self.expand(a, env, op_env, cur_except, lex_at, depth + 1)).collect();
        Some(Expr::new(ExprKind::Builtin { op, args: expanded? }, span))
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_enabled(
        &mut self,
        args: &[Expr],
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        let expanded = self.with_in_enabled(|this| {
            args.iter().map(|a| this.expand(a, env, op_env, cur_except, lex_at, depth + 1)).collect::<Option<Vec<_>>>()
        })?;
        Some(Expr::new(ExprKind::Builtin { op: B::Enabled, args: expanded }, span))
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_op_arg_arity(
        &mut self,
        e: &Expr,
        arity: usize,
        reject_native_lit: bool,
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        let ov = self.eval_op_arg(e, env, op_env, lex_at)?;
        let is_lit = |b: &Expr| matches!(&*b.kind, ExprKind::Num(_) | ExprKind::Str(_));
        match ov {
            OpBinding::Lambda { params, body, env: mut cap_env, op_env: cap_op_env, lex_at: lam_at } if params.len() == arity => {
                if reject_native_lit && is_lit(&body) {
                    return None;
                }
                let mut fresh = Vec::with_capacity(arity);
                for &p in &params {
                    if self.program.locals[p.idx()].arity != 0 {
                        return None;
                    }
                    let id = self.alloc_local();
                    cap_env.insert(p, (Expr::new(ExprKind::Local(id), span), cur_except));
                    fresh.push(id);
                }
                let body = self.expand(&body, &cap_env, &cap_op_env, cur_except, lam_at, depth + 1)?;
                Some(Expr::new(ExprKind::Lambda { params: fresh, body }, span))
            }
            OpBinding::Ref(op) => {
                if reject_native_lit {
                    if let OpRef::Def(d) = op {
                        let def = &self.program.defs[d.idx()];
                        if def.builtin.is_none() {
                            if let DefKind::Op(raw_body) = &def.kind {
                                if is_lit(raw_body) {
                                    return None;
                                }
                            }
                        }
                    }
                }
                let fresh: Vec<LocalId> = (0..arity).map(|_| self.alloc_local()).collect();
                let args: Vec<Expr> = fresh.iter().map(|&id| Expr::new(ExprKind::Local(id), span)).collect();
                let body = self.expand_apply(op, &args, env, op_env, cur_except, lex_at, span, depth + 1)?;
                Some(Expr::new(ExprKind::Lambda { params: fresh, body }, span))
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_def(
        &mut self,
        id: DefId,
        args: &[Expr],
        env: &EnvMap,
        op_env: &HashMap<LocalId, OpBinding>,
        cur_except: Option<usize>,
        lex_at: Option<usize>,
        span: Span,
        depth: usize,
    ) -> Option<Expr> {
        if let Some((owner, value)) = self.overrides.value_override(id) {
            return self.overrides.apply_value_def(id, owner, value, args);
        }
        let target = self.overrides.resolve_def_target(id)?;
        if target != id {
            // Expand the actual arguments in the caller's context once for
            // the certificate's override obligation; the call itself binds
            // the raw arguments below.
            let expanded_args =
                args.iter().map(|a| self.expand(a, env, op_env, cur_except, lex_at, depth + 1)).collect::<Option<Vec<_>>>()?;
            let result = self.apply_def(target, args, env, op_env, cur_except, lex_at, span, depth)?;
            self.overrides.record_def_override(id, target, &expanded_args, &result)?;
            return Some(result);
        }
        if self.mode == NormMode::Equiv && !self.active_rec.is_empty() {
            if self.active_rec.last().is_some_and(|r| r.def_id == id) {
                return self.expand_active_rec_call(id, args, env, op_env, cur_except, lex_at, span, depth);
            }
            if self.active_rec.iter().any(|r| r.def_id == id) {
                return None;
            }
        }
        if matches!(self.mode, NormMode::Choose | NormMode::Equiv | NormMode::Erasure) && args.is_empty() {
            if let Some(val) = self.let_vals.get(&id) {
                return Some(val.clone());
            }
            if let Some(lit) = self.int_def_lits.get(&id) {
                return Some(Expr::new(ExprKind::CfgLiteral(lit.clone()), span));
            }
        }
        let d = &self.program.defs[id.idx()];
        if let Some(op) = d.builtin {
            // A builtin operator replaced through this definition: the
            // replacement body runs at every use of the operator.
            if let Some((_, replacement)) = self.overrides.builtin_override(op) {
                return self.apply_def(replacement, args, env, op_env, cur_except, lex_at, span, depth);
            }
            return self.apply_builtin(op, args, env, op_env, cur_except, lex_at, span, depth);
        }
        if matches!(self.mode, NormMode::Choose | NormMode::Equiv | NormMode::Erasure)
            && !args.is_empty()
            && !self.stack.contains(&id)
            && d.params.len() == args.len()
            && (!self.program.is_strict_call_def(id) || strict_call_preserves_args(self.program, d))
        {
            let sum_only = self.mode == NormMode::Choose;
            if let DefKind::Op(body) = &d.kind {
                for (k, &s_local) in d.params.iter().enumerate() {
                    if let Some(matched) =
                        folds::match_rec_fold_body(self.program, id, s_local, Some((&d.params, k)), body, sum_only, &|did| {
                            self.overrides.replaces_body(did)
                        })
                    {
                        return self.expand_op_fold(id, k, s_local, &matched, args, env, op_env, cur_except, lex_at, span, depth);
                    }
                }
                if self.mode == NormMode::Equiv {
                    for k in 0..d.params.len() {
                        if let Some(matched) = rec::match_fix_set_body(self.program, id, &d.params, k, body) {
                            return self.expand_fix_set(id, k, &matched, args, env, op_env, cur_except, lex_at, span, depth);
                        }
                    }
                    for k in 0..d.params.len() {
                        if let Some(matched) = rec::match_iter_rec_body(id, &d.params, k, body) {
                            return self.expand_iter_rec(id, k, &matched, args, env, op_env, cur_except, lex_at, span, depth);
                        }
                    }
                    if self.is_recursive_def(id) {
                        match self.try_expand_first_order_rec(id, args, env, op_env, cur_except, lex_at, span, depth) {
                            Ok(Some(res)) => return Some(res),
                            Ok(None) => {}
                            Err(()) => return None,
                        }
                    }
                }
            }
        }
        if matches!(self.mode, NormMode::Erasure | NormMode::Threshold) && self.is_recursive_def(id) {
            if d.params.len() != args.len() || d.params.iter().any(|p| self.program.locals[p.idx()].arity != 0) {
                return None;
            }
            let cfg = self.overrides.cfg()?;
            opaque_recursive_def_vars(self.program, cfg, id, &mut self.opaque_vars_cache)?;
            let expanded_args =
                args.iter().map(|a| self.expand(a, env, op_env, cur_except, lex_at, depth + 1)).collect::<Option<Vec<_>>>()?;
            return Some(Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: expanded_args }, span));
        }
        if self.stack.contains(&id) || d.params.len() != args.len() {
            return None;
        }
        if self.program.is_strict_call_def(id) && !strict_call_preserves_args(self.program, d) {
            return None;
        }
        let mut scope = env.clone();
        let mut op_scope = op_env.clone();
        self.bind_call_args(&d.params, args, env, op_env, &mut scope, &mut op_scope, cur_except, lex_at, depth)?;
        let is_plain_nullary = args.is_empty() && matches!(d.kind, DefKind::Op(_));
        let body = super::def_body(d)?;
        let def_at = self.let_at.get(&id).copied().unwrap_or(None);
        let result = self.with_stack_frame(id, |this| this.expand(&body, &scope, &op_scope, cur_except, def_at, depth + 1));
        if is_plain_nullary || !self.blocks_targets() {
            result
        } else {
            result.map(block_non_target)
        }
    }
}

#[cfg(test)]
mod guard_tests {
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    #[test]
    fn raii_scope_guards_restore_state_on_early_return_and_unwind() {
        let dir = tlx_testkit::TempDir::new("sym-norm-raii");
        let path = dir.write("M.tla", "---- MODULE M ----\nVARIABLE x\nInit == x = 0\n====\n");
        let prog = Program::load(&path, &[]).unwrap();
        let mut norm = SymNormalizer::new(&prog);
        let span = Span::default();
        let sentinel = Expr::new(ExprKind::Num(1), span);

        assert!(norm
            .with_stack_frame(DefId(0), |n| {
                assert_eq!(n.stack, vec![DefId(0)]);
                None::<()>
            })
            .is_none());
        assert!(norm.stack.is_empty());

        let _ = catch_unwind(AssertUnwindSafe(|| {
            norm.with_stack_frame(DefId(1), |n| {
                n.with_at_frame(sentinel.clone(), |n, idx| {
                    n.with_let_at(&[DefId(2)], Some(idx), |n| {
                        n.with_in_enabled(|n| {
                            n.with_const_frame(ConstId(0), |n| {
                                n.with_isolated_active_rec(
                                    ActiveRec { def_id: DefId(3), varying: 0, invariant_args: vec![], saw_rec_call: false },
                                    |_| -> Option<Expr> {
                                        panic!("simulated unwind");
                                    },
                                );
                                None
                            })
                        })
                    })
                })
            });
        }));
        assert!(norm.stack.is_empty());
        assert!(norm.at_stack.is_empty());
        assert!(norm.let_at.is_empty());
        assert!(!norm.in_enabled);
        assert!(norm.active_rec.is_empty());
        // Pushing the same ConstId again succeeds only if `with_const_frame` popped it on unwind.
        assert!(norm.with_const_frame(ConstId(0), |_| Some(sentinel.clone())).is_some());
    }
}
