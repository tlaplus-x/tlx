//! HIR init/step branch, guard, `SymTest`, `SymTransfer`, and state/action
//! observation lowering into the composed `ThresholdSymRule` Lean IR.
//!
//! Shares the structural lowering core (`LowerEnv`, `ThresholdBackend`,
//! `lower_init_terms`, `lower_step_terms`, `lower_scalar_seed`,
//! `lower_scalar_transfer`, `lower_slot_update`, `lower_test`,
//! `lower_nat_set_with`, `check_cmp_cap`) with `threshold/lean.rs`.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use tlx_front::cfg::Config;

use crate::{builtins::Builtin as B, hir::*, Program};

use super::super::super::{
    binding,
    domain::{Atom, Domains},
    equiv_sym::{classify_key_set_for_int_group, fold_form_conj, lower::LowerCtx, AtomKey, GroupInfo, MovedKeys},
    mentions_local,
    sym_totality::Shape,
    try_subst_local, Branch, CheckSpec,
};
use super::super::{
    lean::{
        check_cmp_cap, fold_test, lower_init_terms, lower_nat_set_with, lower_scalar_seed, lower_scalar_transfer, lower_slot_update,
        lower_step_terms, lower_test, pure_bool, CheckedCmp, LowerEnv, ThresholdBackend, MAX_LOWER_WORK,
    },
    shape::{self, MapSeedShape, MapTransferShape, SlotUpdate},
    CounterKind, CounterSpec,
};
use super::{InitBranchData, SlotEntrySpec, SlotLayout, StepBranchData, TemplateSpec};

pub(super) struct LoweredModel {
    pub(super) init_branches: Vec<InitBranchData>,
    pub(super) step_branches: Vec<StepBranchData>,
    pub(super) obs_test: String,
    pub(super) init_obs_test: String,
    pub(super) constraint_test: String,
    pub(super) action_constraint_form: String,
    pub(super) action_obs_form: String,
}

#[derive(Clone, Copy)]
enum CmpTarget<'a> {
    Scalar(usize),
    Map(&'a str),
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_all<'a>(
    program: &'a Program,
    cfg: &'a Config,
    domains: &'a Domains,
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    counters: &'a BTreeMap<VarId, CounterSpec>,
    layout: &'a SlotLayout,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
    ctx: &mut LowerCtx<'a>,
    opaque_cache: &mut HashMap<DefId, Option<BTreeSet<VarId>>>,
) -> Option<LoweredModel> {
    let mut env = LowerEnv { program, cfg, domains, counters, opaque_cache, remaining: MAX_LOWER_WORK };
    let mut backend = SymBackend {
        groups,
        all_keys,
        scalar_slot: &layout.scalar_slot,
        map_entries: &layout.map_entries,
        templates: &layout.templates,
        ctx,
    };

    let mut init_branches = Vec::with_capacity(initial.len());
    for b in initial {
        init_branches.push(backend.lower_init_branch(&mut env, b)?);
    }

    let mut step_branches = Vec::with_capacity(steps.len());
    for b in steps {
        step_branches.push(backend.lower_step_branch(&mut env, b)?);
    }

    let obs_test = backend.lower_test_conj(&mut env, spec.invariants, false)?;
    let init_obs_test = backend.lower_test_conj(&mut env, spec.init_props, false)?;
    let constraint_test = backend.lower_test_conj(&mut env, spec.constraints, false)?;
    let action_constraint_form = backend.lower_action_conj(&mut env, spec.action_constraints)?;
    let action_obs_form = backend.lower_action_conj(&mut env, spec.action_props)?;

    Some(LoweredModel { init_branches, step_branches, obs_test, init_obs_test, constraint_test, action_constraint_form, action_obs_form })
}

struct SymBackend<'a, 'c> {
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    scalar_slot: &'a BTreeMap<VarId, usize>,
    map_entries: &'a BTreeMap<VarId, Vec<SlotEntrySpec>>,
    templates: &'a [TemplateSpec],
    ctx: &'c mut LowerCtx<'a>,
}

impl<'a> SymBackend<'a, '_> {
    fn with_scope<S, T>(
        &mut self,
        setup: impl FnOnce(&mut crate::optimize::phase::equiv_sym::lower::LowerScope<'_, 'a>) -> Option<S>,
        body: impl FnOnce(&mut SymBackend<'a, '_>, S) -> Option<T>,
    ) -> Option<T> {
        let groups = self.groups;
        let all_keys = self.all_keys;
        let scalar_slot = self.scalar_slot;
        let map_entries = self.map_entries;
        let templates = self.templates;
        self.ctx.with_scope(|scope| {
            let state = setup(scope)?;
            let mut scoped = SymBackend { groups, all_keys, scalar_slot, map_entries, templates, ctx: scope };
            body(&mut scoped, state)
        })
    }

    fn lower_init_branch(&mut self, env: &mut LowerEnv<'_>, b: &Branch) -> Option<InitBranchData> {
        self.with_scope(
            |scope| scope.lower_witness_bounds(&b.bounds, false, None),
            |this, bounds| {
                let mut guards = Vec::new();
                lower_init_terms(env, this, b, &mut guards)?;
                let mut seeds = Vec::with_capacity(this.templates.len());
                for tmpl in this.templates {
                    let seed = match tmpl {
                        TemplateSpec::Scalar { var } => {
                            let rhs = binding(b, *var, false)?;
                            lower_scalar_seed(env, this, &rhs)?
                        }
                        TemplateSpec::MapFixed { var, key } => {
                            let rhs = binding(b, *var, false)?;
                            this.lower_map_seed(env, Some(key), &rhs)?
                        }
                        TemplateSpec::MapSym { var } => {
                            let rhs = binding(b, *var, false)?;
                            this.lower_map_seed(env, None, &rhs)?
                        }
                    };
                    seeds.push(seed);
                }
                Some(InitBranchData { bounds, guard: fold_form_conj(guards), seeds })
            },
        )
    }

    fn lower_map_seed(&mut self, env: &mut LowerEnv<'_>, fixed_key: Option<&Atom>, rhs: &Expr) -> Option<String> {
        env.tick(1)?;
        match shape::map_seed_shape(rhs)? {
            MapSeedShape::FnConstruct { local, body, .. } => {
                if mentions_local(body, local) {
                    let key = fixed_key?;
                    let key_expr = env.domains.atom_expr(key, body.span)?;
                    let subst = try_subst_local(body, local, &key_expr)?;
                    return lower_scalar_seed(env, self, &subst);
                }
                lower_scalar_seed(env, self, body)
            }
            MapSeedShape::Ite { cond, then, els } => {
                let c = self.ctx.lower_form(cond, false)?;
                let t = self.lower_map_seed(env, fixed_key, then)?;
                let f = self.lower_map_seed(env, fixed_key, els)?;
                Some(self.seed_ite(&c, &t, &f))
            }
        }
    }

    fn lower_step_branch(&mut self, env: &mut LowerEnv<'_>, b: &Branch) -> Option<StepBranchData> {
        self.with_scope(
            |scope| scope.lower_witness_bounds(&b.bounds, true, None),
            |this, bounds| {
                let mut guards = Vec::new();
                lower_step_terms(env, this, b, &mut guards, true)?;
                let mut transfers = Vec::with_capacity(this.templates.len());
                for tmpl in this.templates {
                    let tr = match tmpl {
                        TemplateSpec::Scalar { var } => {
                            let rhs = binding(b, *var, true)?;
                            lower_scalar_transfer(env, this, *var, &rhs, true)?
                        }
                        TemplateSpec::MapFixed { var, key } => {
                            let rhs = binding(b, *var, true)?;
                            this.lower_map_transfer(env, *var, Some(key), &rhs)?
                        }
                        TemplateSpec::MapSym { var } => {
                            let rhs = binding(b, *var, true)?;
                            this.lower_map_transfer(env, *var, None, &rhs)?
                        }
                    };
                    transfers.push(tr);
                }
                Some(StepBranchData { bounds, guard: fold_test::<Self>(guards, "conj", true), transfers })
            },
        )
    }

    fn lower_map_transfer(&mut self, env: &mut LowerEnv<'_>, var: VarId, fixed_key: Option<&Atom>, rhs: &Expr) -> Option<String> {
        env.tick(1)?;
        match shape::map_transfer_shape(var, rhs)? {
            MapTransferShape::Keep => Some("SymTransfer.keep".to_string()),
            MapTransferShape::FnConstruct { local, body, .. } => {
                let idx = Expr::new(ExprKind::Local(local), body.span);
                self.lower_map_slot_transfer(env, var, &idx, body, Some(local), fixed_key)
            }
            MapTransferShape::Except(updates) => {
                let mut result = "SymTransfer.keep".to_string();
                for (idx, val) in updates {
                    let upd = self.lower_map_slot_transfer(env, var, idx, val, None, fixed_key)?;
                    let key_expr = self.ctx.lower_expr(idx, true)?;
                    env.tick(key_expr.len() + upd.len() + result.len())?;
                    result = format!("(SymTransfer.ifKeyEq {key_expr} {upd} {result})");
                }
                Some(result)
            }
            MapTransferShape::Ite { cond, then, els } => {
                let c = lower_test(env, self, cond, true)?;
                let t = self.lower_map_transfer(env, var, fixed_key, then)?;
                let f = self.lower_map_transfer(env, var, fixed_key, els)?;
                env.tick(c.len() + t.len() + f.len())?;
                Some(format!("(SymTransfer.ite {c} {t} {f})"))
            }
        }
    }

    fn lower_map_slot_transfer(
        &mut self,
        env: &mut LowerEnv<'_>,
        var: VarId,
        idx: &Expr,
        val: &Expr,
        ctor_local: Option<LocalId>,
        fixed_key: Option<&Atom>,
    ) -> Option<String> {
        env.tick(1)?;
        let update = shape::map_slot_update(env.domains, var, idx, val)?;
        if let SlotUpdate::Ite { cond, then, els } = update {
            // Handle `IF local = keyExpr THEN ... ELSE ...` or local-dependent guards
            // inside `[local \in D |-> ...]`.
            if let Some(l) = ctor_local {
                if let ExprKind::Builtin { op: B::Eq, args } = &*cond.kind {
                    if args.len() == 2 {
                        let other = if matches!(&*args[0].kind, ExprKind::Local(x) if *x == l) {
                            Some(&args[1])
                        } else if matches!(&*args[1].kind, ExprKind::Local(x) if *x == l) {
                            Some(&args[0])
                        } else {
                            None
                        };
                        if let Some(key_e) = other {
                            if !mentions_local(key_e, l) {
                                let key_expr = self.ctx.lower_expr(key_e, true)?;
                                let t = self.lower_map_slot_transfer(env, var, idx, then, ctor_local, fixed_key)?;
                                let f = self.lower_map_slot_transfer(env, var, idx, els, ctor_local, fixed_key)?;
                                env.tick(key_expr.len() + t.len() + f.len())?;
                                return Some(format!("(SymTransfer.ifKeyEq {key_expr} {t} {f})"));
                            }
                        }
                    }
                }
                if mentions_local(cond, l) {
                    let key = fixed_key?;
                    let key_expr = env.domains.atom_expr(key, cond.span)?;
                    let subst_cond = try_subst_local(cond, l, &key_expr)?;
                    let c = lower_test(env, self, &subst_cond, true)?;
                    let t = self.lower_map_slot_transfer(env, var, idx, then, ctor_local, fixed_key)?;
                    let f = self.lower_map_slot_transfer(env, var, idx, els, ctor_local, fixed_key)?;
                    env.tick(c.len() + t.len() + f.len())?;
                    return Some(format!("(SymTransfer.ite {c} {t} {f})"));
                }
            }
            return lower_slot_update(env, self, SlotUpdate::Ite { cond, then, els }, true, &mut |env, this, sub| {
                this.lower_map_slot_transfer(env, var, idx, sub, ctor_local, fixed_key)
            });
        }
        lower_slot_update(env, self, update, true, &mut |env, this, sub| {
            this.lower_map_slot_transfer(env, var, idx, sub, ctor_local, fixed_key)
        })
    }

    fn lower_test_conj(&mut self, env: &mut LowerEnv<'_>, preds: &[Expr], allow_prime: bool) -> Option<String> {
        let parts = preds.iter().map(|p| lower_test(env, self, p, allow_prime)).collect::<Option<Vec<_>>>()?;
        Some(fold_test::<Self>(parts, "conj", true))
    }

    fn lower_action_conj(&mut self, env: &mut LowerEnv<'_>, preds: &[Expr]) -> Option<String> {
        let mut forms = Vec::with_capacity(preds.len());
        for p in preds {
            if !env.independent(p, Self::ALLOW_MAP_DOMAIN) {
                return None;
            }
            forms.push(self.ctx.lower_action_pred(p)?);
        }
        Some(fold_form_conj(forms))
    }

    fn expand_quant_sym(
        &mut self,
        env: &mut LowerEnv<'_>,
        kind: QuantKind,
        rest: &[(LocalId, &Expr, Vec<usize>, Vec<usize>)],
        body: &Expr,
        allow_prime: bool,
    ) -> Option<String> {
        let Some(((id, set_expr, sym_groups, fixed_ids), tail)) = rest.split_first() else {
            return lower_test(env, self, body, allow_prime);
        };
        let is_all = matches!(kind, QuantKind::Forall);
        let mut parts = Vec::new();
        for &gi in sym_groups {
            let inner = self.with_scope(
                |scope| {
                    scope.bind_local(*id, Some(set_expr));
                    Some(())
                },
                |this, ()| this.expand_quant_sym(env, kind, tail, body, allow_prime),
            )?;
            let ctor = if is_all { "allGroup" } else { "someGroup" };
            parts.push(format!("(SymTest.{ctor} ⟨{gi}, by decide⟩ {inner})"));
        }
        if !fixed_ids.is_empty() {
            let inner = self.with_scope(
                |scope| {
                    scope.bind_local(*id, Some(set_expr));
                    Some(())
                },
                |this, ()| this.expand_quant_sym(env, kind, tail, body, allow_prime),
            )?;
            let ids_str = fixed_ids.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
            let ctor = if is_all { "allFixed" } else { "someFixed" };
            parts.push(format!("(SymTest.{ctor} [{ids_str}] {inner})"));
        }
        Some(fold_test::<Self>(parts, if is_all { "conj" } else { "disj" }, is_all))
    }

    fn emit_cmp(&self, env: &mut LowerEnv<'_>, var: VarId, target: CmpTarget<'_>, op: B, thresh: i128) -> Option<String> {
        let cap = env.counters.get(&var)?.cap;
        match check_cmp_cap(env, cap, op, thresh)? {
            CheckedCmp::Const(truth) => Some(pure_bool::<Self>(truth)),
            CheckedCmp::Cmp(cmp_ctor, t) => match target {
                CmpTarget::Scalar(k) => Some(format!("(SymTest.cmpScalar ⟨{k}, by decide⟩ {cmp_ctor} {t} (by decide))")),
                CmpTarget::Map(key_expr) => {
                    let entries = self.map_entries.get(&var)?;
                    let entries_str = entries
                        .iter()
                        .map(|e| match e {
                            SlotEntrySpec::FixedKey { slot, atom_id } => format!("(SlotEntry.fixedKey ⟨{slot}, by decide⟩ {atom_id})"),
                            SlotEntrySpec::SymGroup { off, group } => format!("(SlotEntry.symGroup {off} ⟨{group}, by decide⟩)"),
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    Some(format!("(SymTest.cmpMap [{entries_str}] {key_expr} {cmp_ctor} {t})"))
                }
            },
        }
    }

    fn lower_nat_set(&self, env: &mut LowerEnv<'_>, var: VarId, target: CmpTarget<'_>, set: &Expr) -> Option<String> {
        lower_nat_set_with::<Self>(env, set, |env, op, thresh| self.emit_cmp(env, var, target, op, thresh))
    }
}

impl ThresholdBackend for SymBackend<'_, '_> {
    const ALLOW_MAP_DOMAIN: bool = false;
    const TEST_PREFIX: &'static str = "SymTest";
    const TRANSFER_PREFIX: &'static str = "SymTransfer";
    const TRUE_ATOM: &'static str = "(Form.truth true)";
    const FALSE_ATOM: &'static str = "(Form.truth false)";

    fn seed_const(&self, n: i128) -> String {
        format!("(SymSeed.const {n})")
    }

    fn seed_ite(&self, c: &str, t: &str, f: &str) -> String {
        format!("(SymSeed.ite {c} {t} {f})")
    }

    fn pure_form(&mut self, _env: &mut LowerEnv<'_>, e: &Expr, allow_prime: bool) -> Option<String> {
        self.ctx.lower_form(e, allow_prime)
    }

    fn lower_quant(&mut self, env: &mut LowerEnv<'_>, kind: QuantKind, bounds: &[Bound], body: &Expr, allow_prime: bool) -> Option<String> {
        let mut flat: Vec<(LocalId, &Expr, Vec<usize>, Vec<usize>)> = Vec::new();
        for b in bounds {
            let BoundVars::Many(ids) = &b.vars else { return None };
            let set_atoms = env.domains.exact_set(&b.set)?;
            let int_group = match self.ctx.infer_expr_shape(&b.set) {
                Shape::Set { elem, .. } => match &*elem {
                    Shape::IntKey { groups: mask } if mask.count_ones() == 1 => Some(mask.trailing_zeros() as usize),
                    _ => None,
                },
                _ => None,
            };
            let (sym_groups, fixed_atoms) = classify_key_set_for_int_group(&set_atoms, self.groups, self.all_keys, int_group)?;
            for &gi in &sym_groups {
                self.ctx.mark_group_used(1u16 << gi);
            }
            let mut fixed_ids = Vec::with_capacity(fixed_atoms.len());
            for a in &fixed_atoms {
                let ak = AtomKey::from_key_free_atom(a, self.all_keys)?;
                fixed_ids.push(self.ctx.atom_id_of(ak));
            }
            for &id in ids {
                flat.push((id, &b.set, sym_groups.clone(), fixed_ids.clone()));
            }
        }
        self.expand_quant_sym(env, kind, &flat, body, allow_prime)
    }

    fn lower_scalar_cmp(&mut self, env: &mut LowerEnv<'_>, var: VarId, op: B, thresh: i128) -> Option<String> {
        let &k = self.scalar_slot.get(&var)?;
        self.emit_cmp(env, var, CmpTarget::Scalar(k), op, thresh)
    }

    fn lower_map_cmp(&mut self, env: &mut LowerEnv<'_>, var: VarId, idx: &Expr, op: B, thresh: i128, allow_prime: bool) -> Option<String> {
        if !self.map_entries.contains_key(&var) {
            return None;
        }
        let key_expr = self.ctx.lower_expr(idx, allow_prime)?;
        self.emit_cmp(env, var, CmpTarget::Map(&key_expr), op, thresh)
    }

    fn lower_scalar_membership(&mut self, env: &mut LowerEnv<'_>, var: VarId, set: &Expr) -> Option<String> {
        let &k = self.scalar_slot.get(&var)?;
        self.lower_nat_set(env, var, CmpTarget::Scalar(k), set)
    }

    fn lower_whole_map_membership(&mut self, env: &mut LowerEnv<'_>, var: VarId, domain: &Expr, range: &Expr) -> Option<String> {
        let entries = self.map_entries.get(&var)?.clone();
        let CounterKind::Map(expected_keys) = &env.counters.get(&var)?.kind else { return None };
        if env.domains.exact_set(domain).as_ref() != Some(expected_keys) {
            return None;
        }
        let mut parts = Vec::new();
        for entry in entries {
            match entry {
                SlotEntrySpec::FixedKey { slot, .. } => {
                    parts.push(self.lower_nat_set(env, var, CmpTarget::Scalar(slot), range)?);
                }
                SlotEntrySpec::SymGroup { group, .. } => {
                    let inner = self.with_scope(
                        |scope| {
                            scope.push_temp();
                            Some(())
                        },
                        |this, ()| this.lower_nat_set(env, var, CmpTarget::Map("(Expr.localVar 0)"), range),
                    )?;
                    parts.push(format!("(SymTest.allGroup ⟨{group}, by decide⟩ {inner})"));
                }
            }
        }
        Some(fold_test::<Self>(parts, "conj", true))
    }

    fn lower_map_entry_membership(
        &mut self,
        env: &mut LowerEnv<'_>,
        var: VarId,
        idx: &Expr,
        set: &Expr,
        allow_prime: bool,
    ) -> Option<String> {
        if !self.map_entries.contains_key(&var) {
            return None;
        }
        let key_expr = self.ctx.lower_expr(idx, allow_prime)?;
        self.lower_nat_set(env, var, CmpTarget::Map(&key_expr), set)
    }
}
