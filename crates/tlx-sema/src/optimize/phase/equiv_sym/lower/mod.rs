//! Lower normalized HIR formulas and set predicates into the shared `equiv_sym`
//! flat-arena IR (`RuleIr`) with explicit De Bruijn local bindings.
//!
//! Scoped frame state lives in [`scope`], core value expressions in [`expr`],
//! `EXCEPT` paths and comprehensions in [`comprehension`], constant sets and
//! atom classification in [`sets`], and partial `Init` lowering in [`init`].

mod comprehension;
mod expr;
mod init;
mod scope;
mod sets;
#[cfg(test)]
mod tests;

pub(in crate::optimize::phase) use scope::LowerScope;

use std::collections::BTreeMap;
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use super::const_eval::{self, ConstOracle, ConstVal};
use super::ir::{self, ExprId, FormId, RuleExpr, RuleForm, RuleIr, RuleSetPred, RuleVar, SetPredId};
use super::output::{OwnedForms, SafetyFormIds};
use super::{AtomKey, GroupInfo, GroupMask, MovedKeys};
use crate::optimize::phase::sym_totality::{CheckEnv, InitEvalPlan, Shape, TotalityChecker};
use crate::optimize::phase::SymGroupKind;
use crate::{builtins::Builtin as B, hir::*, Program};

const MAX_NODES: usize = 60_000;
const MAX_EMITTED_BYTES: usize = 1_000_000;

/// One local slot on the De Bruijn stack (`0` = top / innermost).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Local(LocalId, AtomKind),
    At,
    Temp,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AtomKind {
    Unknown,
    Atom,
    AtomSet,
}

pub(in crate::optimize::phase) struct LowerCtx<'a> {
    var_map: Vec<Option<usize>>,
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    consts: &'a BTreeMap<ConstId, &'a CfgValue>,
    totality: &'a TotalityChecker<'a>,
    check_env: CheckEnv,
    in_verified_quant: bool,
    locals: Vec<Slot>,
    nodes: usize,
    emitted_bytes: usize,
    pub(in crate::optimize::phase) ir: RuleIr,
    pub(in crate::optimize::phase) used_groups: GroupMask,
    pub(in crate::optimize::phase) atoms: Vec<AtomKey>,
    atom_ids: BTreeMap<AtomKey, usize>,
    pub(in crate::optimize::phase) atom_ops: Vec<String>,
    atom_op_ids: BTreeMap<String, usize>,
    pub(in crate::optimize::phase) atom_set_ops: Vec<String>,
    atom_set_op_ids: BTreeMap<String, usize>,
    pub(in crate::optimize::phase) atom_set_aggs: Vec<String>,
    atom_set_agg_ids: BTreeMap<String, usize>,
    pub(in crate::optimize::phase) atom_rels: Vec<String>,
    atom_rel_ids: BTreeMap<String, usize>,
    pub(in crate::optimize::phase) atom_preds: Vec<String>,
    atom_pred_ids: BTreeMap<String, usize>,
    subgroup_generators: Option<&'a [Vec<Vec<usize>>]>,
    const_oracle: Option<&'a dyn ConstOracle>,
    pub(in crate::optimize::phase) lowered_consts: Vec<ConstVal>,
    lowered_const_ids: BTreeMap<ConstVal, usize>,
    recheck_choose_key_free: bool,
    active_rec: Option<DefId>,
    init_eval_plan: Option<InitEvalPlan>,
}

impl<'a> LowerCtx<'a> {
    pub(in crate::optimize::phase) fn new(
        program: &'a Program,
        groups: &'a [GroupInfo],
        all_keys: &'a MovedKeys,
        consts: &'a BTreeMap<ConstId, &'a CfgValue>,
        totality: &'a TotalityChecker<'a>,
    ) -> Self {
        Self::new_with_oracle(program, groups, all_keys, consts, totality, None)
    }

    pub(in crate::optimize::phase) fn new_with_oracle(
        program: &'a Program,
        groups: &'a [GroupInfo],
        all_keys: &'a MovedKeys,
        consts: &'a BTreeMap<ConstId, &'a CfgValue>,
        totality: &'a TotalityChecker<'a>,
        const_oracle: Option<&'a dyn ConstOracle>,
    ) -> Self {
        let var_map = (0..program.vars.len()).map(Some).collect();
        Self::with_var_map(var_map, groups, all_keys, consts, totality, None, const_oracle)
    }

    pub(in crate::optimize::phase) fn for_subgroup(
        program: &'a Program,
        groups: &'a [GroupInfo],
        all_keys: &'a MovedKeys,
        consts: &'a BTreeMap<ConstId, &'a CfgValue>,
        totality: &'a TotalityChecker<'a>,
        generators: &'a [Vec<Vec<usize>>],
        const_oracle: Option<&'a dyn ConstOracle>,
    ) -> Self {
        let var_map = (0..program.vars.len()).map(Some).collect();
        Self::with_var_map(var_map, groups, all_keys, consts, totality, Some(generators), const_oracle)
    }

    pub(in crate::optimize::phase) fn with_retained_and_oracle(
        program: &'a Program,
        groups: &'a [GroupInfo],
        all_keys: &'a MovedKeys,
        consts: &'a BTreeMap<ConstId, &'a CfgValue>,
        totality: &'a TotalityChecker<'a>,
        retained: &[VarId],
        const_oracle: Option<&'a dyn ConstOracle>,
    ) -> Self {
        let mut var_map = vec![None; program.vars.len()];
        for (slot, &v) in retained.iter().enumerate() {
            var_map[v.idx()] = Some(slot);
        }
        Self::with_var_map(var_map, groups, all_keys, consts, totality, None, const_oracle)
    }

    fn with_var_map(
        var_map: Vec<Option<usize>>,
        groups: &'a [GroupInfo],
        all_keys: &'a MovedKeys,
        consts: &'a BTreeMap<ConstId, &'a CfgValue>,
        totality: &'a TotalityChecker<'a>,
        subgroup_generators: Option<&'a [Vec<Vec<usize>>]>,
        const_oracle: Option<&'a dyn ConstOracle>,
    ) -> Self {
        Self {
            var_map,
            groups,
            all_keys,
            consts,
            totality,
            check_env: CheckEnv::default(),
            in_verified_quant: false,
            locals: Vec::new(),
            nodes: 0,
            emitted_bytes: 0,
            ir: RuleIr::new(),
            used_groups: 0,
            atoms: Vec::new(),
            atom_ids: BTreeMap::new(),
            atom_ops: Vec::new(),
            atom_op_ids: BTreeMap::new(),
            atom_set_ops: Vec::new(),
            atom_set_op_ids: BTreeMap::new(),
            atom_set_aggs: Vec::new(),
            atom_set_agg_ids: BTreeMap::new(),
            atom_rels: Vec::new(),
            atom_rel_ids: BTreeMap::new(),
            atom_preds: Vec::new(),
            atom_pred_ids: BTreeMap::new(),
            subgroup_generators,
            const_oracle,
            lowered_consts: Vec::new(),
            lowered_const_ids: BTreeMap::new(),
            recheck_choose_key_free: false,
            active_rec: None,
            init_eval_plan: None,
        }
    }

    pub(in crate::optimize::phase) fn enable_choose_key_free_recheck(&mut self) {
        self.recheck_choose_key_free = true;
    }

    pub(in crate::optimize::phase) fn all_keys(&self) -> &MovedKeys {
        self.all_keys
    }

    pub(in crate::optimize::phase) fn form_truth(&mut self, value: bool) -> Option<FormId> {
        self.ir.push_form(RuleForm::Truth(value))
    }

    /// Lower a pure expression using `retained` as the temporary `Fin N` state
    /// variable mapping, restoring the original `var_map` on every exit path.
    pub(in crate::optimize::phase) fn lower_expr_ir_with_vars(&mut self, e: &Expr, retained: &[VarId]) -> Option<ExprId> {
        let mut temp_map = vec![None; self.var_map.len()];
        for (slot, &v) in retained.iter().enumerate() {
            if v.idx() >= temp_map.len() {
                return None;
            }
            temp_map[v.idx()] = Some(slot);
        }
        let saved = std::mem::replace(&mut self.var_map, temp_map);
        let res = self.lower_expr_rec(e, false, false);
        self.var_map = saved;
        res
    }

    pub(in crate::optimize::phase) fn enable_partial_mode(&mut self, init_plan: InitEvalPlan) {
        self.check_env.set_partial_key_free(true);
        self.init_eval_plan = Some(init_plan);
    }

    pub(super) fn expr(&mut self, e: RuleExpr) -> Option<ExprId> {
        self.ir.push_expr(e)
    }

    pub(super) fn form(&mut self, f: RuleForm) -> Option<FormId> {
        self.ir.push_form(f)
    }

    pub(super) fn set_pred(&mut self, s: RuleSetPred) -> Option<SetPredId> {
        self.ir.push_set_pred(s)
    }

    pub(super) fn int_groups_mask(&self) -> GroupMask {
        let mut mask: GroupMask = 0;
        for (gi, g) in self.groups.iter().enumerate() {
            if g.kind == SymGroupKind::Int {
                mask |= 1 << gi;
            }
        }
        mask
    }

    /// In subgroup-certificate mode, evaluate a closed expression into a finite
    /// `ConstVal` (lifting orbit-complete `SymGroupKind::Int` positions when
    /// stabilized by `subgroup_generators`), verify it is fixed by every subgroup
    /// generator, intern it in `lowered_consts`, and emit `RuleVar::Const(cid)`.
    /// When `require_int_key` is true, only succeeds if the lifted constant actually
    /// contains at least one `SymGroupKind::Int` key.
    pub(super) fn try_lower_subgroup_const(&mut self, e: &Expr, require_int_key: bool) -> Option<ExprId> {
        let gens = self.subgroup_generators?;
        let val = const_eval::eval_stabilized_closed_const(
            self.groups,
            self.all_keys,
            &|cid| self.consts.get(&cid).copied(),
            self.const_oracle,
            Some(gens),
            e,
        )?;
        if require_int_key && (val.used_groups() & self.int_groups_mask()) == 0 {
            return None;
        }
        self.used_groups |= val.used_groups();
        let cid = if let Some(&id) = self.lowered_const_ids.get(&val) {
            id
        } else {
            let id = self.lowered_consts.len();
            self.lowered_consts.push(val.clone());
            self.lowered_const_ids.insert(val, id);
            id
        };
        self.expr(RuleExpr::Var(RuleVar::Const(cid)))
    }

    /// In full-product mode (`subgroup_generators.is_none()`), lower a closed
    /// key-free constant expression (`val.used_groups() == 0`) directly into
    /// `RuleIr` literals so totality and lowering stay lockstep.
    pub(super) fn try_lower_key_free_const(&mut self, e: &Expr) -> Option<ExprId> {
        if self.subgroup_generators.is_some() {
            return None;
        }
        let val = const_eval::eval_stabilized_closed_const(
            self.groups,
            self.all_keys,
            &|cid| self.consts.get(&cid).copied(),
            self.const_oracle,
            None,
            e,
        )?;
        self.lower_key_free_const_val(&val)
    }

    fn lower_key_free_const_val(&mut self, val: &ConstVal) -> Option<ExprId> {
        self.bump()?;
        match val {
            ConstVal::Key(_, _) => None,
            ConstVal::Atom(a) => {
                if let AtomKey::Str(s) = a {
                    let id = self.str_atom_id(s)?;
                    return self.expr(RuleExpr::Atom(id));
                }
                if let AtomKey::Model(m) = a {
                    if self.all_keys.contains_model(m) {
                        return None;
                    }
                }
                let id = self.atom_id(a.clone());
                self.expr(RuleExpr::Atom(id))
            }
            ConstVal::Seq(xs) => {
                let items: Vec<_> = xs.iter().map(|x| self.lower_key_free_const_val(x)).collect::<Option<_>>()?;
                self.expr(RuleExpr::SeqLit(items))
            }
            ConstVal::Set(xs) => {
                let items: Vec<_> = xs.iter().map(|x| self.lower_key_free_const_val(x)).collect::<Option<_>>()?;
                self.expr(RuleExpr::SetEnum(items))
            }
            ConstVal::Fn(map) => {
                if map.is_empty() {
                    return self.expr(RuleExpr::SeqLit(Vec::new()));
                }
                if const_eval::is_record_map(map) {
                    let mut pairs = Vec::with_capacity(map.len());
                    for (k, v) in map {
                        let ConstVal::Atom(AtomKey::Str(name)) = k else { return None };
                        let fid = self.str_atom_id(name)?;
                        let ev = self.lower_key_free_const_val(v)?;
                        pairs.push((fid, ev));
                    }
                    return self.expr(RuleExpr::RecLit(pairs));
                }
                let mut iter = map.iter();
                let (k0, v0) = iter.next()?;
                let ek0 = self.lower_key_free_const_val(k0)?;
                let ev0 = self.lower_key_free_const_val(v0)?;
                let mut acc = self.expr(RuleExpr::ColonGt(ek0, ev0))?;
                for (k, v) in iter {
                    let ek = self.lower_key_free_const_val(k)?;
                    let ev = self.lower_key_free_const_val(v)?;
                    let entry = self.expr(RuleExpr::ColonGt(ek, ev))?;
                    acc = self.expr(RuleExpr::AtAt(acc, entry))?;
                }
                Some(acc)
            }
        }
    }

    pub(super) fn var_lean_idx(&self, v: VarId) -> Option<usize> {
        self.var_map.get(v.idx()).copied().flatten()
    }

    fn bump(&mut self) -> Option<()> {
        self.nodes += 1;
        (self.nodes <= MAX_NODES && self.emitted_bytes <= MAX_EMITTED_BYTES).then_some(())
    }

    fn remaining_bytes(&self) -> usize {
        MAX_EMITTED_BYTES.saturating_sub(self.emitted_bytes)
    }

    fn commit_bytes(&mut self, s: String) -> Option<String> {
        self.emitted_bytes = self.emitted_bytes.saturating_add(s.len());
        (self.emitted_bytes <= MAX_EMITTED_BYTES).then_some(s)
    }

    pub(in crate::optimize::phase) fn render_form_committed(&mut self, id: FormId) -> Option<String> {
        let s = self.ir.render_form(id, self.groups.len(), self.subgroup_generators.is_some(), self.remaining_bytes())?;
        self.commit_bytes(s)
    }

    pub(in crate::optimize::phase) fn render_expr_committed(&mut self, id: ExprId) -> Option<String> {
        let s = self.ir.render_expr(id, self.groups.len(), self.subgroup_generators.is_some(), self.remaining_bytes())?;
        self.commit_bytes(s)
    }

    pub(in crate::optimize::phase) fn render_set_pred_committed(&mut self, id: SetPredId) -> Option<String> {
        let s = self.ir.render_set_pred(id, self.groups.len(), self.subgroup_generators.is_some(), self.remaining_bytes())?;
        self.commit_bytes(s)
    }

    pub(in crate::optimize::phase) fn render_safety_forms(&mut self, ids: &SafetyFormIds) -> Option<OwnedForms> {
        Some(OwnedForms {
            init: self.render_form_committed(ids.init)?,
            next: self.render_form_committed(ids.next)?,
            obs: self.render_form_committed(ids.obs)?,
            init_obs: self.render_form_committed(ids.init_obs)?,
            constraint: self.render_form_committed(ids.constraint)?,
            action_constraint: self.render_form_committed(ids.action_constraint)?,
            action_obs: self.render_form_committed(ids.action_obs)?,
            constrained: ids.constrained,
        })
    }

    fn atom_id(&mut self, key: AtomKey) -> usize {
        if let Some(&id) = self.atom_ids.get(&key) {
            return id;
        }
        let id = self.atoms.len();
        self.atoms.push(key.clone());
        self.atom_ids.insert(key, id);
        id
    }

    fn atom_op_id(&mut self, label: &str) -> usize {
        if let Some(&id) = self.atom_op_ids.get(label) {
            return id;
        }
        let id = self.atom_ops.len();
        self.atom_ops.push(label.to_string());
        self.atom_op_ids.insert(label.to_string(), id);
        id
    }

    fn atom_set_op_id(&mut self, label: &str) -> usize {
        if let Some(&id) = self.atom_set_op_ids.get(label) {
            return id;
        }
        let id = self.atom_set_ops.len();
        self.atom_set_ops.push(label.to_string());
        self.atom_set_op_ids.insert(label.to_string(), id);
        id
    }

    fn atom_set_agg_id(&mut self, label: &str) -> usize {
        if let Some(&id) = self.atom_set_agg_ids.get(label) {
            return id;
        }
        let id = self.atom_set_aggs.len();
        self.atom_set_aggs.push(label.to_string());
        self.atom_set_agg_ids.insert(label.to_string(), id);
        id
    }

    fn atom_rel_id(&mut self, label: &str) -> usize {
        if let Some(&id) = self.atom_rel_ids.get(label) {
            return id;
        }
        let id = self.atom_rels.len();
        self.atom_rels.push(label.to_string());
        self.atom_rel_ids.insert(label.to_string(), id);
        id
    }

    fn atom_pred_id(&mut self, label: &str) -> usize {
        if let Some(&id) = self.atom_pred_ids.get(label) {
            return id;
        }
        let id = self.atom_preds.len();
        self.atom_preds.push(label.to_string());
        self.atom_pred_ids.insert(label.to_string(), id);
        id
    }

    fn lookup_local(&self, id: LocalId) -> Option<usize> {
        self.locals.iter().rev().position(|&s| matches!(s, Slot::Local(l, _) if l == id))
    }

    fn local_atom_kind(&self, id: LocalId) -> AtomKind {
        self.locals
            .iter()
            .rev()
            .find_map(|&s| match s {
                Slot::Local(l, k) if l == id => Some(k),
                _ => None,
            })
            .unwrap_or(AtomKind::Unknown)
    }

    fn elem_atom_kind(&self, set_expr: &Expr) -> AtomKind {
        if self.is_definitely_atom_set(set_expr) {
            return AtomKind::Atom;
        }
        if let ExprKind::Builtin { op: B::Subset, args } = &*set_expr.kind {
            if args.len() == 1 && self.is_definitely_atom_set(&args[0]) {
                return AtomKind::AtomSet;
            }
        }
        if let ExprKind::Builtin { op: B::KSubset, args } = &*set_expr.kind {
            if args.len() == 2 && self.is_definitely_atom_set(&args[1]) {
                return AtomKind::AtomSet;
            }
        }
        AtomKind::Unknown
    }

    fn lookup_at(&self) -> Option<usize> {
        self.locals.iter().rev().position(|&s| s == Slot::At)
    }

    fn mask_lean(&self, mask: GroupMask) -> String {
        let mut out = String::new();
        ir::write_group_mask(&mut out, self.groups.len(), mask);
        out
    }

    fn str_groups_mask(&self) -> GroupMask {
        let mut mask: GroupMask = 0;
        for (gi, g) in self.groups.iter().enumerate() {
            if g.kind == SymGroupKind::Str {
                mask |= 1 << gi;
            }
        }
        mask
    }

    fn int_expr(&mut self, n: i128) -> Option<ExprId> {
        let id = self.atom_id(AtomKey::Int(n));
        self.expr(RuleExpr::Atom(id))
    }

    /// Lower a key-free string literal or record field name; fails closed (`None`)
    /// if `s` belongs to any active `SymGroupKind::Str` group.
    fn str_atom_id(&mut self, s: &Arc<str>) -> Option<usize> {
        if self.all_keys.contains_str(s) {
            return None;
        }
        Some(self.atom_id(AtomKey::Str(s.clone())))
    }

    pub(in crate::optimize::phase) fn lower_form_ir(&mut self, e: &Expr, allow_prime: bool) -> Option<FormId> {
        self.with_used_groups_rollback(|ctx| ctx.lower_form_rec(e, allow_prime, false, allow_prime))
    }

    pub(in crate::optimize::phase) fn lower_action_pred_ir(&mut self, e: &Expr) -> Option<FormId> {
        self.with_used_groups_rollback(|ctx| ctx.lower_form_rec(e, true, false, false))
    }

    /// Lower a top-level temporal action atom or fairness step matching TLC's
    /// `LNAction.eval` evaluation order: for top-level `<<A>>_v`, check `v' # v`
    /// first and short-circuit `A` on stuttering steps (`v' = v`).
    /// Pass `in_action_pos = true` only when `A` has been verified covered by
    /// `Next` in partial mode (so `¬ stepErr s` rules out witness-order errors).
    pub(in crate::optimize::phase) fn lower_liveness_action_atom_ir(&mut self, e: &Expr, in_action_pos: bool) -> Option<FormId> {
        self.with_used_groups_rollback(|ctx| {
            if let ExprKind::AngleAction { action, sub } = &*e.kind {
                let fu = ctx.lower_unchanged(sub)?;
                let neg_fu = ctx.form(RuleForm::Neg(fu))?;
                let fa = ctx.lower_form_rec(action, true, false, in_action_pos)?;
                ctx.form(RuleForm::Conj(neg_fu, fa))
            } else {
                ctx.lower_form_rec(e, true, false, in_action_pos)
            }
        })
    }

    /// Lower an action inside explicit `ENABLED(e)`.
    /// When `allow_partial == false`, resets `partial_key_free = false` so the
    /// lowered action is strictly total (required for short-circuiting
    /// `Interp::enabled` whenever witness-order independence is not proved).
    /// Even when `allow_partial == true`, any `<<A>>_sub` / `[A]_sub` subscript
    /// is lowered strictly total to match `check_enabled_action_with_mode`.
    pub(in crate::optimize::phase) fn lower_enabled_ir(&mut self, e: &Expr, allow_partial: bool) -> Option<FormId> {
        self.with_used_groups_rollback(|ctx| {
            if allow_partial {
                match &*e.kind {
                    ExprKind::AngleAction { action, sub } => {
                        let fa = ctx.lower_form_rec(action, true, false, true)?;
                        let fu = ctx.with_scope(|scope| {
                            scope.set_partial_key_free(false);
                            scope.lower_unchanged(sub)
                        })?;
                        let neg_fu = ctx.form(RuleForm::Neg(fu))?;
                        ctx.form(RuleForm::Conj(fa, neg_fu))
                    }
                    ExprKind::BoxAction { action, sub } => {
                        let fa = ctx.lower_form_rec(action, true, false, false)?;
                        let fu = ctx.with_scope(|scope| {
                            scope.set_partial_key_free(false);
                            scope.lower_unchanged(sub)
                        })?;
                        ctx.form(RuleForm::Disj(fa, fu))
                    }
                    _ => ctx.lower_form_rec(e, true, false, true),
                }
            } else {
                ctx.with_scope(|scope| {
                    scope.set_partial_key_free(false);
                    scope.lower_form_rec(e, true, false, false)
                })
            }
        })
    }

    pub(in crate::optimize::phase) fn lower_form(&mut self, e: &Expr, allow_prime: bool) -> Option<String> {
        self.with_used_groups_rollback(|ctx| {
            let id = ctx.lower_form_rec(e, allow_prime, false, allow_prime)?;
            ctx.render_form_committed(id)
        })
    }

    pub(in crate::optimize::phase) fn lower_action_pred(&mut self, e: &Expr) -> Option<String> {
        self.with_used_groups_rollback(|ctx| {
            let id = ctx.lower_form_rec(e, true, false, false)?;
            ctx.render_form_committed(id)
        })
    }

    pub(in crate::optimize::phase) fn lower_expr(&mut self, e: &Expr, allow_prime: bool) -> Option<String> {
        self.with_used_groups_rollback(|ctx| {
            let id = ctx.lower_expr_rec(e, allow_prime, false)?;
            ctx.render_expr_committed(id)
        })
    }

    pub(in crate::optimize::phase) fn lower_set_pred(&mut self, e: &Expr, allow_prime: bool) -> Option<String> {
        self.with_used_groups_rollback(|ctx| {
            let id = ctx.lower_set_pred_rec(e, allow_prime, false)?;
            ctx.render_set_pred_committed(id)
        })
    }

    pub(in crate::optimize::phase) fn str_atom_id_checked(&mut self, s: &Arc<str>) -> Option<usize> {
        self.str_atom_id(s)
    }

    pub(in crate::optimize::phase) fn lookup_local_index(&self, id: LocalId) -> Option<usize> {
        self.lookup_local(id)
    }

    pub(in crate::optimize::phase) fn local_depth(&self) -> usize {
        self.locals.len()
    }

    pub(in crate::optimize::phase) fn mask_lean_str(&self, mask: GroupMask) -> String {
        self.mask_lean(mask)
    }

    pub(in crate::optimize::phase) fn apply_positive_fact(&mut self, fact: &Expr) {
        self.totality.apply_positive_fact(fact, false, &mut self.check_env);
    }

    pub(in crate::optimize::phase) fn infer_expr_shape(&self, e: &Expr) -> Shape {
        self.totality.infer_expr_shape(e, false, &self.check_env)
    }

    pub(in crate::optimize::phase) fn atom_id_of(&mut self, key: AtomKey) -> usize {
        self.atom_id(key)
    }

    pub(in crate::optimize::phase) fn mark_group_used(&mut self, mask: GroupMask) {
        self.used_groups |= mask;
    }

    fn lower_form_rec(&mut self, e: &Expr, allow_prime: bool, in_prime: bool, in_action_pos: bool) -> Option<FormId> {
        self.bump()?;
        match &*e.kind {
            ExprKind::Bool(b) => self.form(RuleForm::Truth(*b)),
            ExprKind::And(es) => {
                if es.is_empty() {
                    return self.form(RuleForm::Truth(true));
                }
                self.with_scope(|scope| {
                    let mut acc = scope.lower_form_rec(&es[0], allow_prime, in_prime, in_action_pos)?;
                    scope.apply_positive_fact_at(&es[0], in_prime);
                    for item in &es[1..] {
                        let rhs = scope.lower_form_rec(item, allow_prime, in_prime, in_action_pos)?;
                        acc = scope.form(RuleForm::Conj(acc, rhs))?;
                        scope.apply_positive_fact_at(item, in_prime);
                    }
                    Some(acc)
                })
            }
            ExprKind::Or(es) => {
                if es.is_empty() {
                    return self.form(RuleForm::Truth(false));
                }
                self.with_scope(|scope| {
                    let mut acc = scope.lower_form_rec(&es[0], allow_prime, in_prime, in_action_pos)?;
                    if !in_action_pos {
                        scope.apply_negative_fact_at(&es[0], in_prime);
                    }
                    for item in &es[1..] {
                        let rhs = scope.lower_form_rec(item, allow_prime, in_prime, in_action_pos)?;
                        acc = scope.form(RuleForm::Disj(acc, rhs))?;
                        if !in_action_pos {
                            scope.apply_negative_fact_at(item, in_prime);
                        }
                    }
                    Some(acc)
                })
            }
            ExprKind::If { cond, then, els } => {
                let c = self.lower_form_rec(cond, allow_prime, in_prime, false)?;
                self.with_scope(|scope| {
                    scope.apply_positive_fact_at(cond, in_prime);
                    let y = scope.lower_form_rec(then, allow_prime, in_prime, in_action_pos)?;
                    scope.reset_check_env_to_entry();
                    scope.apply_negative_fact_at(cond, in_prime);
                    let n = scope.lower_form_rec(els, allow_prime, in_prime, in_action_pos)?;
                    scope.form(RuleForm::Ite(c, y, n))
                })
            }
            ExprKind::Case { arms, other } => self.lower_case(
                arms,
                other.as_ref(),
                allow_prime,
                in_prime,
                |ctx, body| ctx.lower_form_rec(body, allow_prime, in_prime, in_action_pos),
                |ctx, c, y, n| ctx.form(RuleForm::Ite(c, y, n)),
            ),
            ExprKind::BoxAction { action, sub } => {
                if !allow_prime || in_prime {
                    return None;
                }
                let fa = self.lower_form_rec(action, allow_prime, false, false)?;
                let fu = self.lower_unchanged(sub)?;
                self.form(RuleForm::Disj(fa, fu))
            }
            ExprKind::AngleAction { action, sub } => {
                if !allow_prime || in_prime {
                    return None;
                }
                let fa = self.lower_form_rec(action, allow_prime, false, in_action_pos)?;
                let fu = self.lower_unchanged(sub)?;
                let neg_fu = self.form(RuleForm::Neg(fu))?;
                self.form(RuleForm::Conj(fa, neg_fu))
            }
            ExprKind::Quant { kind, bounds, body } => self.lower_quant(*kind, bounds, body, allow_prime, in_prime, in_action_pos),
            ExprKind::Builtin { op, args } => self.lower_builtin_form(e, *op, args, allow_prime, in_prime, in_action_pos),
            _ => {
                let expr = self.lower_expr_rec(e, allow_prime, in_prime)?;
                self.form(RuleForm::OfExpr(expr))
            }
        }
    }

    pub(super) fn lower_case<T: Copy, F, M>(
        &mut self,
        arms: &[(Expr, Expr)],
        other: Option<&Expr>,
        allow_prime: bool,
        in_prime: bool,
        mut lower_body: F,
        mut mk_ite: M,
    ) -> Option<T>
    where
        F: FnMut(&mut Self, &Expr) -> Option<T>,
        M: FnMut(&mut Self, FormId, T, T) -> Option<T>,
    {
        self.with_scope(|scope| {
            let mut lowered_arms = Vec::with_capacity(arms.len());
            for (cond, body) in arms {
                let c = scope.lower_form_rec(cond, allow_prime, in_prime, false)?;
                let arm_saved = scope.snapshot_check_env();
                scope.apply_positive_fact_at(cond, in_prime);
                let y = lower_body(scope, body)?;
                scope.replace_check_env(arm_saved);
                scope.apply_negative_fact_at(cond, in_prime);
                lowered_arms.push((c, y));
            }
            let base = match other {
                Some(o) => lower_body(scope, o)?,
                None => {
                    if arms.is_empty() || !scope.check_env.is_unreachable() {
                        return None;
                    }
                    let (last_c, last_y) = lowered_arms.pop()?;
                    mk_ite(scope, last_c, last_y, last_y)?
                }
            };
            let mut acc = base;
            for (c, y) in lowered_arms.into_iter().rev() {
                acc = mk_ite(scope, c, y, acc)?;
            }
            Some(acc)
        })
    }

    fn lower_builtin_form(
        &mut self,
        e: &Expr,
        op: B,
        args: &[Expr],
        allow_prime: bool,
        in_prime: bool,
        in_action_pos: bool,
    ) -> Option<FormId> {
        match (op, args) {
            (B::Not, [a]) => {
                let inner = self.lower_form_rec(a, allow_prime, in_prime, false)?;
                self.form(RuleForm::Neg(inner))
            }
            (B::Implies, [a, b]) => {
                let fa = self.lower_form_rec(a, allow_prime, in_prime, false)?;
                let fb = self.with_scope(|scope| {
                    scope.apply_positive_fact_at(a, in_prime);
                    scope.lower_form_rec(b, allow_prime, in_prime, false)
                })?;
                self.form(RuleForm::Impl(fa, fb))
            }
            (B::Equiv, [a, b]) => {
                let fa = self.lower_form_rec(a, allow_prime, in_prime, false)?;
                let fb = self.lower_form_rec(b, allow_prime, in_prime, false)?;
                self.form(RuleForm::Iff(fa, fb))
            }
            (B::Eq, [a, b]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                self.form(RuleForm::Eq(ea, eb))
            }
            (B::Neq, [a, b]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                let eq = self.form(RuleForm::Eq(ea, eb))?;
                self.form(RuleForm::Neg(eq))
            }
            (B::In, [a, s]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let sp = self.lower_set_pred_rec(s, allow_prime, in_prime)?;
                self.form(RuleForm::Mem(ea, sp))
            }
            (B::NotIn, [a, s]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let sp = self.lower_set_pred_rec(s, allow_prime, in_prime)?;
                let mem = self.form(RuleForm::Mem(ea, sp))?;
                self.form(RuleForm::Neg(mem))
            }
            (B::SubsetEq, [a, b]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let sp = self.lower_set_pred_rec(b, allow_prime, in_prime)?;
                self.form(RuleForm::SubsetEq(ea, sp))
            }
            (B::Unchanged, [arg]) => {
                if !allow_prime || in_prime {
                    return None;
                }
                self.lower_unchanged(arg)
            }
            (B::Prime, [arg]) => {
                if !allow_prime || in_prime {
                    return None;
                }
                self.lower_form_rec(arg, allow_prime, true, false)
            }
            (B::Lt | B::Le | B::Gt | B::Ge, [a, b]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                let id = self.atom_rel_id(op.name());
                self.form(RuleForm::AtomRel { id, args: vec![ea, eb] })
            }
            (B::IsFiniteSet, [s]) => {
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                self.form(RuleForm::IsFiniteSet(es))
            }
            (B::IsABag, [b]) => {
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                self.form(RuleForm::IsABag(eb))
            }
            (B::BagIn, [elem, b]) => {
                let ee = self.lower_expr_rec(elem, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                self.form(RuleForm::BagIn(ee, eb))
            }
            (B::SqSubseteq, [b1, b2]) => {
                let e1 = self.lower_expr_rec(b1, allow_prime, in_prime)?;
                let e2 = self.lower_expr_rec(b2, allow_prime, in_prime)?;
                self.form(RuleForm::SqSubseteq(e1, e2))
            }
            (B::IsInjective, [f]) => {
                let ef = self.lower_expr_rec(f, allow_prime, in_prime)?;
                let l0_d1 = self.expr(RuleExpr::LocalVar(0))?;
                let dom1_e = self.expr(RuleExpr::Domain(l0_d1))?;
                let dom1 = self.set_pred(RuleSetPred::Expr(dom1_e))?;
                let l1_d2 = self.expr(RuleExpr::LocalVar(1))?;
                let dom2_e = self.expr(RuleExpr::Domain(l1_d2))?;
                let dom2 = self.set_pred(RuleSetPred::Expr(dom2_e))?;
                let f1 = self.expr(RuleExpr::LocalVar(2))?;
                let x1 = self.expr(RuleExpr::LocalVar(1))?;
                let app1 = self.expr(RuleExpr::FnApp(f1, x1))?;
                let f2 = self.expr(RuleExpr::LocalVar(2))?;
                let x2 = self.expr(RuleExpr::LocalVar(0))?;
                let app2 = self.expr(RuleExpr::FnApp(f2, x2))?;
                let lhs = self.form(RuleForm::Eq(app1, app2))?;
                let eq_x1 = self.expr(RuleExpr::LocalVar(1))?;
                let eq_x2 = self.expr(RuleExpr::LocalVar(0))?;
                let rhs = self.form(RuleForm::Eq(eq_x1, eq_x2))?;
                let imp = self.form(RuleForm::Impl(lhs, rhs))?;
                let all2 = self.form(RuleForm::All(dom2, imp))?;
                let all1 = self.form(RuleForm::All(dom1, all2))?;
                self.form(RuleForm::LetBind(ef, all1))
            }
            (B::TLCEval, [a]) => self.lower_form_rec(a, allow_prime, in_prime, in_action_pos),
            (B::Assert, _) => None,
            _ => {
                let expr = self.lower_expr_rec(e, allow_prime, in_prime)?;
                self.form(RuleForm::OfExpr(expr))
            }
        }
    }

    pub(super) fn lower_erased_branch_ir(
        &mut self,
        b: &crate::optimize::phase::Branch,
        omitted: &[VarId],
        allow_prime: bool,
    ) -> Option<(Vec<SetPredId>, FormId)> {
        self.with_scope(|scope| {
            let mut doms = Vec::new();
            let body_id = scope.lower_erased_bounds(&b.bounds, &b.terms, omitted, allow_prime, &mut doms)?;
            Some((doms, body_id))
        })
    }

    pub(super) fn branches_to_form_id(&mut self, branches: &[(Vec<SetPredId>, FormId)]) -> Option<FormId> {
        let mut acc = self.form(RuleForm::Truth(false))?;
        for (doms, body) in branches.iter().rev() {
            let mut bform = *body;
            for &d in doms.iter().rev() {
                bform = self.form(RuleForm::Some(d, bform))?;
            }
            acc = self.form(RuleForm::Disj(bform, acc))?;
        }
        Some(acc)
    }

    fn lower_erased_bounds(
        &mut self,
        bounds: &[Bound],
        terms: &[Expr],
        omitted: &[VarId],
        allow_prime: bool,
        doms: &mut Vec<SetPredId>,
    ) -> Option<FormId> {
        if bounds.is_empty() {
            return self.lower_erased_terms(terms, omitted, allow_prime);
        }
        let b = &bounds[0];
        let rest = &bounds[1..];
        match &b.vars {
            BoundVars::Many(ids) => {
                let ak = self.elem_atom_kind(&b.set);
                let (elem_shape, dom_origin) = self.totality.bound_elem_info(&b.set, false, &self.check_env);
                self.with_scope(|scope| {
                    for &id in ids {
                        let dom = scope.lower_set_pred_rec(&b.set, allow_prime, false)?;
                        doms.push(dom);
                        scope.bind_local_raw(id, ak, elem_shape.clone(), dom_origin.clone());
                    }
                    scope.lower_erased_bounds(rest, terms, omitted, allow_prime, doms)
                })
            }
            BoundVars::Tuple(ids) if rest.is_empty() => {
                let elem_shapes = self.totality.prove_tuple_set_arity(&b.set, ids.len(), false, &self.check_env)?;
                let dom = self.lower_set_pred_rec(&b.set, allow_prime, false)?;
                doms.push(dom);
                self.with_temp_local(|ctx| {
                    ctx.bind_tuple_for_form(ids, &elem_shapes, 0, |ctx| ctx.lower_erased_terms(terms, omitted, allow_prime))
                })
            }
            BoundVars::Tuple(_) => None,
        }
    }

    fn lower_erased_terms(&mut self, terms: &[Expr], omitted: &[VarId], allow_prime: bool) -> Option<FormId> {
        let mut acc: Option<FormId> = None;
        for term in terms {
            let lowered = match &*term.kind {
                ExprKind::Builtin { op: B::Eq, args }
                    if args.len() == 2 && crate::optimize::phase::variable(&args[0], allow_prime).is_some_and(|v| omitted.contains(&v)) =>
                {
                    continue;
                }
                ExprKind::Builtin { op: B::Unchanged, args } if allow_prime && args.len() == 1 => {
                    self.lower_unchanged_frame(&args[0], omitted)?
                }
                _ => self.lower_form_rec(term, allow_prime, false, allow_prime)?,
            };
            acc = Some(match acc {
                None => lowered,
                Some(prev) => self.form(RuleForm::Conj(prev, lowered))?,
            });
            self.totality.apply_positive_fact(term, false, &mut self.check_env);
        }
        match acc {
            Some(f) => Some(f),
            None => self.form(RuleForm::Truth(true)),
        }
    }

    fn lower_unchanged_frame(&mut self, arg: &Expr, omitted: &[VarId]) -> Option<FormId> {
        match &*arg.kind {
            ExprKind::Var(v) if omitted.contains(v) => self.form(RuleForm::Truth(true)),
            ExprKind::Var(v) => {
                let idx = self.var_lean_idx(*v)?;
                let rv = RuleVar::State(idx);
                let pv = self.expr(RuleExpr::PrimeVar(rv))?;
                let cv = self.expr(RuleExpr::Var(rv))?;
                self.form(RuleForm::Eq(pv, cv))
            }
            ExprKind::Tuple(es) => {
                let mut acc: Option<FormId> = None;
                for item in es {
                    let rhs = self.lower_unchanged_frame(item, omitted)?;
                    if matches!(self.ir.form(rhs), RuleForm::Truth(true)) {
                        continue;
                    }
                    acc = Some(match acc {
                        None => rhs,
                        Some(prev) => self.form(RuleForm::Conj(prev, rhs))?,
                    });
                }
                match acc {
                    Some(f) => Some(f),
                    None => self.form(RuleForm::Truth(true)),
                }
            }
            _ => self.lower_unchanged(arg),
        }
    }

    fn lower_unchanged(&mut self, arg: &Expr) -> Option<FormId> {
        match &*arg.kind {
            ExprKind::Var(v) => {
                let idx = self.var_lean_idx(*v)?;
                let rv = RuleVar::State(idx);
                let pv = self.expr(RuleExpr::PrimeVar(rv))?;
                let cv = self.expr(RuleExpr::Var(rv))?;
                self.form(RuleForm::Eq(pv, cv))
            }
            ExprKind::Tuple(es) => {
                if es.is_empty() {
                    return self.form(RuleForm::Truth(true));
                }
                let mut acc = self.lower_unchanged(&es[0])?;
                for item in &es[1..] {
                    let rhs = self.lower_unchanged(item)?;
                    acc = self.form(RuleForm::Conj(acc, rhs))?;
                }
                Some(acc)
            }
            _ => {
                let lhs = self.lower_expr_rec(arg, true, true)?;
                let rhs = self.lower_expr_rec(arg, true, false)?;
                self.form(RuleForm::Eq(lhs, rhs))
            }
        }
    }

    fn lower_quant(
        &mut self,
        kind: QuantKind,
        bounds: &[Bound],
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        in_action_pos: bool,
    ) -> Option<FormId> {
        let body_action_pos = in_action_pos && kind == QuantKind::Exists && allow_prime && !in_prime;
        if !self.in_verified_quant {
            let quant_expr = Expr::new(ExprKind::Quant { kind, bounds: bounds.to_vec(), body: body.clone() }, body.span);
            let ok = if body_action_pos {
                self.totality.check_action_quant_safe(&quant_expr, in_prime, &self.check_env)
            } else {
                self.totality.check_form_total(&quant_expr, allow_prime, in_prime, &self.check_env)
            };
            if !ok {
                return None;
            }
            return self.with_scope(|scope| {
                scope.enter_verified_quant();
                scope.lower_quant_with_eager_bounds(kind, bounds, body, allow_prime, in_prime, body_action_pos, None)
            });
        }
        self.lower_quant_with_eager_bounds(kind, bounds, body, allow_prime, in_prime, body_action_pos, None)
    }

    /// Lower a quantifier preserving `tlx-eval`'s eager left-to-right domain evaluation
    /// across simultaneous bounds in the same quantifier (`bounds.len() >= 2`) under
    /// partial mode, while leaving explicitly nested single-bound quantifiers lazy.
    #[allow(clippy::too_many_arguments)]
    fn lower_quant_with_eager_bounds(
        &mut self,
        kind: QuantKind,
        bounds: &[Bound],
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        in_action_pos: bool,
        init_plan: Option<&InitEvalPlan>,
    ) -> Option<FormId> {
        if self.check_env.is_partial_key_free() && bounds.len() >= 2 {
            let mut all_expr = true;
            let hoisted = self.with_scope(|scope| {
                let mut hoisted_exprs = Vec::with_capacity(bounds.len());
                let mut hoisted_slots = Vec::with_capacity(bounds.len());
                for b in bounds {
                    let Some(e) = scope.lower_expr_rec(&b.set, allow_prime, in_prime) else {
                        all_expr = false;
                        return None;
                    };
                    hoisted_exprs.push(e);
                    hoisted_slots.push(scope.push_temp());
                }
                let mut acc =
                    scope.lower_quant_inner(kind, bounds, body, allow_prime, in_prime, in_action_pos, Some(&hoisted_slots), init_plan)?;
                for e in hoisted_exprs.into_iter().rev() {
                    acc = scope.form(RuleForm::LetBind(e, acc))?;
                }
                Some(acc)
            });
            if all_expr {
                return hoisted;
            }
            // Non-materializable later domains (e.g. `SetPred`-only infinite sets) cannot be
            // hoisted into `Form.letBind`; fail closed unless all later domains are strictly total.
            if !self.totality.check_quant_domains_strict(&bounds[1..], allow_prime, in_prime, &self.check_env) {
                return None;
            }
        }
        self.lower_quant_inner(kind, bounds, body, allow_prime, in_prime, in_action_pos, None, init_plan)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_quant_inner(
        &mut self,
        kind: QuantKind,
        bounds: &[Bound],
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        in_action_pos: bool,
        hoisted_slots: Option<&[usize]>,
        init_plan: Option<&InitEvalPlan>,
    ) -> Option<FormId> {
        if bounds.is_empty() {
            return match init_plan {
                Some(plan) => self.lower_init_form_rec(body, plan),
                None => self.lower_form_rec(body, allow_prime, in_prime, in_action_pos),
            };
        }
        let b = &bounds[0];
        let rest = &bounds[1..];
        let rest_hoisted = hoisted_slots.map(|hs| &hs[1..]);
        let hoisted_slot = hoisted_slots.map(|hs| hs[0]);
        let wrap_quant = |ctx: &mut Self, dom: SetPredId, inner: FormId| match kind {
            QuantKind::Forall => ctx.form(RuleForm::All(dom, inner)),
            QuantKind::Exists => ctx.form(RuleForm::Some(dom, inner)),
        };
        match &b.vars {
            BoundVars::Many(ids) => {
                let ak = self.elem_atom_kind(&b.set);
                let (elem_shape, dom_origin) = self.totality.bound_elem_info(&b.set, in_prime, &self.check_env);
                self.with_scope(|scope| {
                    let mut doms = Vec::with_capacity(ids.len());
                    for &id in ids {
                        let dom = match hoisted_slot {
                            Some(slot) => {
                                let depth = scope.locals.len() - 1 - slot;
                                let lv = scope.expr(RuleExpr::LocalVar(depth))?;
                                scope.set_pred(RuleSetPred::Expr(lv))?
                            }
                            None => scope.lower_set_pred_rec(&b.set, allow_prime, in_prime)?,
                        };
                        doms.push(dom);
                        scope.bind_local_raw(id, ak, elem_shape.clone(), dom_origin.clone());
                    }
                    if !in_action_pos && !scope.totality.is_shape_key_free(&elem_shape) {
                        scope.set_partial_key_free(false);
                    }
                    let mut acc =
                        scope.lower_quant_inner(kind, rest, body, allow_prime, in_prime, in_action_pos, rest_hoisted, init_plan)?;
                    for dom in doms.into_iter().rev() {
                        acc = wrap_quant(scope, dom, acc)?;
                    }
                    Some(acc)
                })
            }
            BoundVars::Tuple(ids) => {
                let elem_shapes = self.totality.prove_tuple_set_arity(&b.set, ids.len(), in_prime, &self.check_env)?;
                let dom = match hoisted_slot {
                    Some(slot) => {
                        let depth = self.locals.len() - 1 - slot;
                        let lv = self.expr(RuleExpr::LocalVar(depth))?;
                        self.set_pred(RuleSetPred::Expr(lv))?
                    }
                    None => self.lower_set_pred_rec(&b.set, allow_prime, in_prime)?,
                };
                self.with_scope(|scope| {
                    if !in_action_pos && !elem_shapes.iter().all(|s| scope.totality.is_shape_key_free(s)) {
                        scope.set_partial_key_free(false);
                    }
                    scope.push_temp();
                    let inner = scope.bind_tuple_for_form(ids, &elem_shapes, 0, |ctx| {
                        ctx.lower_quant_inner(kind, rest, body, allow_prime, in_prime, in_action_pos, rest_hoisted, init_plan)
                    })?;
                    wrap_quant(scope, dom, inner)
                })
            }
        }
    }

    fn bind_tuple_for_form<F>(&mut self, ids: &[LocalId], elem_shapes: &[Shape], tuple_depth: usize, f: F) -> Option<FormId>
    where
        F: FnOnce(&mut Self) -> Option<FormId>,
    {
        self.bind_tuple_step(|ctx, v, b| ctx.form(RuleForm::LetBind(v, b)), ids, elem_shapes, 0, tuple_depth, f)
    }

    fn bind_tuple_expr_step<F>(&mut self, ids: &[LocalId], elem_shapes: &[Shape], idx: usize, tuple_depth: usize, f: F) -> Option<ExprId>
    where
        F: FnOnce(&mut Self) -> Option<ExprId>,
    {
        self.bind_tuple_step(|ctx, v, b| ctx.expr(RuleExpr::LetBind(v, b)), ids, elem_shapes, idx, tuple_depth, f)
    }

    fn bind_tuple_step<T, M, F>(
        &mut self,
        mk_let: M,
        ids: &[LocalId],
        elem_shapes: &[Shape],
        idx: usize,
        tuple_depth: usize,
        f: F,
    ) -> Option<T>
    where
        M: Copy + Fn(&mut Self, ExprId, T) -> Option<T>,
        F: FnOnce(&mut Self) -> Option<T>,
    {
        if idx == ids.len() {
            return f(self);
        }
        let one_based = self.int_expr((idx + 1) as i128)?;
        let tup_var = self.expr(RuleExpr::LocalVar(tuple_depth))?;
        let proj = self.expr(RuleExpr::FnApp(tup_var, one_based))?;
        let body = self.with_local_slot(ids[idx], AtomKind::Unknown, elem_shapes[idx].clone(), None, |ctx| {
            ctx.bind_tuple_step(mk_let, ids, elem_shapes, idx + 1, tuple_depth + 1, f)
        })?;
        mk_let(self, proj, body)
    }

    fn lower_set_pred_rec(&mut self, e: &Expr, allow_prime: bool, in_prime: bool) -> Option<SetPredId> {
        if let Some(sp) = self.with_used_groups_rollback(|ctx| ctx.lower_set_pred_rec_inner(e, allow_prime, in_prime)) {
            return Some(sp);
        }
        let expr = self.try_lower_subgroup_const(e, false)?;
        self.set_pred(RuleSetPred::Expr(expr))
    }

    fn lower_set_pred_rec_inner(&mut self, e: &Expr, allow_prime: bool, in_prime: bool) -> Option<SetPredId> {
        self.bump()?;
        match &*e.kind {
            ExprKind::Const(cid) => {
                let val = *self.consts.get(cid)?;
                if let Some((mask, fixed)) = self.try_group_set(val) {
                    if fixed.is_empty() && mask != 0 {
                        self.used_groups |= mask;
                        return self.set_pred(RuleSetPred::Group(mask));
                    }
                }
                let expr = self.lower_cfg_value(val)?;
                self.set_pred(RuleSetPred::Expr(expr))
            }
            ExprKind::CfgLiteral(val) => {
                if let Some((mask, fixed)) = self.try_group_set(val) {
                    if fixed.is_empty() && mask != 0 {
                        self.used_groups |= mask;
                        return self.set_pred(RuleSetPred::Group(mask));
                    }
                }
                let expr = self.lower_cfg_value(val)?;
                self.set_pred(RuleSetPred::Expr(expr))
            }
            ExprKind::SetEnum(es) => {
                if let Some(cfg_set) = self.try_const_set_enum(es) {
                    if let Some((mask, fixed)) = self.try_group_set(&cfg_set) {
                        if mask != 0 {
                            if fixed.is_empty() {
                                self.used_groups |= mask;
                                return self.set_pred(RuleSetPred::Group(mask));
                            }
                            let expr = self.lower_cfg_value(&cfg_set)?;
                            return self.set_pred(RuleSetPred::Expr(expr));
                        }
                    }
                    if let CfgValue::Set(elems) = &cfg_set {
                        if let Some(ksub) = self.try_symmetric_k_subsets(elems) {
                            return self.set_pred(RuleSetPred::Expr(ksub));
                        }
                    }
                }
                if self.subgroup_generators.is_some() && self.int_groups_mask() != 0 {
                    if let Some(expr) = self.try_lower_subgroup_const(e, true) {
                        return self.set_pred(RuleSetPred::Expr(expr));
                    }
                }
                let items: Vec<_> = es.iter().map(|x| self.lower_expr_rec(x, allow_prime, in_prime)).collect::<Option<_>>()?;
                self.set_pred(RuleSetPred::Enum(items))
            }
            ExprKind::SetFilter { bound, pred } => {
                let dom = self.lower_set_pred_rec(&bound.set, allow_prime, in_prime)?;
                match &bound.vars {
                    BoundVars::Many(ids) if ids.len() == 1 => {
                        let ak = self.elem_atom_kind(&bound.set);
                        let (elem_shape, dom_origin) = self.totality.bound_elem_info(&bound.set, in_prime, &self.check_env);
                        let f = self.with_local_slot(ids[0], ak, elem_shape, dom_origin, |ctx| {
                            ctx.lower_form_rec(pred, allow_prime, in_prime, false)
                        })?;
                        self.set_pred(RuleSetPred::Filter(dom, f))
                    }
                    BoundVars::Tuple(ids) => {
                        let elem_shapes = self.totality.prove_tuple_set_arity(&bound.set, ids.len(), in_prime, &self.check_env)?;
                        let f = self.with_temp_local(|ctx| {
                            ctx.bind_tuple_for_form(ids, &elem_shapes, 0, |ctx| ctx.lower_form_rec(pred, allow_prime, in_prime, false))
                        })?;
                        self.set_pred(RuleSetPred::Filter(dom, f))
                    }
                    _ => None,
                }
            }
            ExprKind::FnSet { domain, range } => {
                let d = self.lower_set_pred_rec(domain, allow_prime, in_prime)?;
                let r = self.lower_set_pred_rec(range, allow_prime, in_prime)?;
                self.set_pred(RuleSetPred::FnSet(d, r))
            }
            ExprKind::RecordSet(fields) => {
                let mut pairs = Vec::with_capacity(fields.len());
                for (name, set) in fields {
                    let fid = self.str_atom_id(name)?;
                    let sp = self.lower_set_pred_rec(set, allow_prime, in_prime)?;
                    pairs.push((fid, sp));
                }
                self.set_pred(RuleSetPred::RecSet(pairs))
            }
            ExprKind::Builtin { op, args } => self.lower_builtin_set_pred(e, *op, args, allow_prime, in_prime),
            _ => {
                let expr = self.lower_expr_rec(e, allow_prime, in_prime)?;
                self.set_pred(RuleSetPred::Expr(expr))
            }
        }
    }

    fn lower_builtin_set_pred(&mut self, e: &Expr, op: B, args: &[Expr], allow_prime: bool, in_prime: bool) -> Option<SetPredId> {
        match (op, args) {
            (B::Nat, []) => {
                let id = self.atom_pred_id("Nat");
                self.set_pred(RuleSetPred::AtomPred(id))
            }
            (B::Int, []) => {
                let id = self.atom_pred_id("Int");
                self.set_pred(RuleSetPred::AtomPred(id))
            }
            (B::StringSet, []) => {
                let id = self.atom_pred_id("STRING");
                let str_mask = self.str_groups_mask();
                let pred = self.set_pred(RuleSetPred::AtomPred(id))?;
                if str_mask != 0 {
                    let grp = self.set_pred(RuleSetPred::Group(str_mask))?;
                    self.set_pred(RuleSetPred::Cup(pred, grp))
                } else {
                    Some(pred)
                }
            }
            (B::Boolean, []) => {
                let t = self.atom_id(AtomKey::Bool(true));
                let f = self.atom_id(AtomKey::Bool(false));
                let et = self.expr(RuleExpr::Atom(t))?;
                let ef = self.expr(RuleExpr::Atom(f))?;
                self.set_pred(RuleSetPred::Enum(vec![et, ef]))
            }
            (B::Subset, [s]) => {
                let inner = self.lower_set_pred_rec(s, allow_prime, in_prime)?;
                self.set_pred(RuleSetPred::Subset(inner))
            }
            (B::KSubset, [k, s]) => {
                let inner = self.lower_set_pred_rec(s, allow_prime, in_prime)?;
                let ek = self.with_temp_local(|ctx| ctx.lower_expr_rec(k, allow_prime, in_prime))?;
                let sub = self.set_pred(RuleSetPred::Subset(inner))?;
                let l0 = self.expr(RuleExpr::LocalVar(0))?;
                let card = self.expr(RuleExpr::Card(l0))?;
                let pred = self.form(RuleForm::Eq(card, ek))?;
                self.set_pred(RuleSetPred::Filter(sub, pred))
            }
            (B::Seq, [s]) => {
                let inner = self.lower_set_pred_rec(s, allow_prime, in_prime)?;
                self.set_pred(RuleSetPred::Seq(inner))
            }
            (B::Cup, [a, b]) => {
                let sa = self.lower_set_pred_rec(a, allow_prime, in_prime)?;
                let sb = self.lower_set_pred_rec(b, allow_prime, in_prime)?;
                self.set_pred(RuleSetPred::Cup(sa, sb))
            }
            (B::Cap, [a, b]) => {
                let sa = self.lower_set_pred_rec(a, allow_prime, in_prime)?;
                let sb = self.lower_set_pred_rec(b, allow_prime, in_prime)?;
                self.set_pred(RuleSetPred::Cap(sa, sb))
            }
            (B::SetMinus, [a, b]) => {
                let sa = self.lower_set_pred_rec(a, allow_prime, in_prime)?;
                let sb = self.lower_set_pred_rec(b, allow_prime, in_prime)?;
                self.set_pred(RuleSetPred::Diff(sa, sb))
            }
            (B::Times, ds) if !ds.is_empty() => {
                let ps: Vec<_> = ds.iter().map(|d| self.lower_set_pred_rec(d, allow_prime, in_prime)).collect::<Option<_>>()?;
                self.set_pred(RuleSetPred::Times(ps))
            }
            (B::TLCEval, [a]) => self.lower_set_pred_rec(a, allow_prime, in_prime),
            _ => {
                let expr = self.lower_expr_rec(e, allow_prime, in_prime)?;
                self.set_pred(RuleSetPred::Expr(expr))
            }
        }
    }
}
