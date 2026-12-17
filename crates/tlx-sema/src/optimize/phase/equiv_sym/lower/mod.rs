//! Lower normalized HIR formulas and set predicates into the `EquivRule` Lean IR
//! with explicit De Bruijn local bindings; value expression and `.cfg` constant
//! lowering live in [`expr`].

mod expr;
mod init;

use std::collections::BTreeMap;
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use super::const_eval::{self, ConstOracle, ConstVal};
use super::{AtomKey, GroupInfo, GroupMask, MovedKeys};
use crate::optimize::phase::sym_totality::{CheckEnv, InitEvalPlan, MvType, Shape, TotalityChecker};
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

    pub(in crate::optimize::phase) fn with_retained(
        program: &'a Program,
        groups: &'a [GroupInfo],
        all_keys: &'a MovedKeys,
        consts: &'a BTreeMap<ConstId, &'a CfgValue>,
        totality: &'a TotalityChecker<'a>,
        retained: &[VarId],
    ) -> Self {
        let mut var_map = vec![None; program.vars.len()];
        for (slot, &v) in retained.iter().enumerate() {
            var_map[v.idx()] = Some(slot);
        }
        Self::with_var_map(var_map, groups, all_keys, consts, totality, None, None)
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

    pub(in crate::optimize::phase) fn enable_partial_mode(&mut self, init_plan: InitEvalPlan) {
        self.check_env.set_partial_key_free(true);
        self.init_eval_plan = Some(init_plan);
    }

    pub(super) fn state_var_term(&self, idx: usize) -> String {
        if self.subgroup_generators.is_some() {
            format!("(.inl ⟨{idx}, by decide⟩)")
        } else {
            format!("⟨{idx}, by decide⟩")
        }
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
    /// generator, intern it in `lowered_consts`, and emit `.inr ⟨cid, by decide⟩`.
    /// When `require_int_key` is true, only succeeds if the lifted constant actually
    /// contains at least one `SymGroupKind::Int` key.
    pub(super) fn try_lower_subgroup_const(&mut self, e: &Expr, require_int_key: bool) -> Option<String> {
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
        Some(format!("(Expr.var (.inr ⟨{cid}, by decide⟩))"))
    }

    /// In full-product mode (`subgroup_generators.is_none()`), lower a closed
    /// key-free constant expression (`val.used_groups() == 0`) directly into
    /// `EquivRule.Expr` literals so totality and lowering stay lockstep.
    pub(super) fn try_lower_key_free_const(&mut self, e: &Expr) -> Option<String> {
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

    fn lower_key_free_const_val(&mut self, val: &ConstVal) -> Option<String> {
        self.bump()?;
        match val {
            ConstVal::Key(_, _) => None,
            ConstVal::Atom(a) => {
                if let AtomKey::Str(s) = a {
                    let id = self.str_atom_id(s)?;
                    return Some(format!("(Expr.atom {id})"));
                }
                if let AtomKey::Model(m) = a {
                    if self.all_keys.contains_model(m) {
                        return None;
                    }
                }
                let id = self.atom_id(a.clone());
                Some(format!("(Expr.atom {id})"))
            }
            ConstVal::Seq(xs) => {
                let items: Vec<_> = xs.iter().map(|x| self.lower_key_free_const_val(x)).collect::<Option<_>>()?;
                self.charge(format!("(Expr.seqLit [{}])", items.join(", ")))
            }
            ConstVal::Set(xs) => {
                let items: Vec<_> = xs.iter().map(|x| self.lower_key_free_const_val(x)).collect::<Option<_>>()?;
                self.charge(format!("(Expr.setEnum [{}])", items.join(", ")))
            }
            ConstVal::Fn(map) => {
                if map.is_empty() {
                    return Some("(Expr.seqLit [])".to_string());
                }
                if const_eval::is_record_map(map) {
                    let mut pairs = Vec::with_capacity(map.len());
                    for (k, v) in map {
                        let ConstVal::Atom(AtomKey::Str(name)) = k else { return None };
                        let fid = self.str_atom_id(name)?;
                        let ev = self.lower_key_free_const_val(v)?;
                        pairs.push(format!("({fid}, {ev})"));
                    }
                    return self.charge(format!("(Expr.recLit [{}])", pairs.join(", ")));
                }
                let mut iter = map.iter();
                let (k0, v0) = iter.next()?;
                let mut acc = format!("(Expr.colonGt {} {})", self.lower_key_free_const_val(k0)?, self.lower_key_free_const_val(v0)?);
                for (k, v) in iter {
                    let entry = format!("(Expr.colonGt {} {})", self.lower_key_free_const_val(k)?, self.lower_key_free_const_val(v)?);
                    acc = self.charge(format!("(Expr.atAt {acc} {entry})"))?;
                }
                self.charge(acc)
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

    /// Guard an intermediate lowered subtree against exceeding the remaining emitted-byte budget
    /// without double-charging descendant bytes at every ancestor.
    fn charge(&self, s: String) -> Option<String> {
        (self.emitted_bytes.saturating_add(s.len()) <= MAX_EMITTED_BYTES).then_some(s)
    }

    /// Commit a completed top-level lowered form/expression against the cumulative byte budget.
    fn commit_bytes(&mut self, s: String) -> Option<String> {
        self.emitted_bytes = self.emitted_bytes.saturating_add(s.len());
        (self.emitted_bytes <= MAX_EMITTED_BYTES).then_some(s)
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
        let mut parts = Vec::new();
        for gi in 0..self.groups.len() {
            if (mask & (1 << gi)) != 0 {
                parts.push(format!("g.val == {gi}"));
            }
        }
        if parts.is_empty() {
            "(fun _ => false)".to_string()
        } else {
            format!("(fun g => {})", parts.join(" || "))
        }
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

    fn int_expr(&mut self, n: i128) -> String {
        let id = self.atom_id(AtomKey::Int(n));
        format!("(Expr.atom {id})")
    }

    /// Lower a key-free string literal or record field name; fails closed (`None`)
    /// if `s` belongs to any active `SymGroupKind::Str` group.
    fn str_atom_id(&mut self, s: &Arc<str>) -> Option<usize> {
        if self.all_keys.contains_str(s) {
            return None;
        }
        Some(self.atom_id(AtomKey::Str(s.clone())))
    }

    pub(in crate::optimize::phase) fn lower_form(&mut self, e: &Expr, allow_prime: bool) -> Option<String> {
        let out = self.lower_form_rec(e, allow_prime, false, allow_prime)?;
        self.commit_bytes(out)
    }

    pub(in crate::optimize::phase) fn lower_action_pred(&mut self, e: &Expr) -> Option<String> {
        let out = self.lower_form_rec(e, true, false, false)?;
        self.commit_bytes(out)
    }

    pub(in crate::optimize::phase) fn lower_expr(&mut self, e: &Expr, allow_prime: bool) -> Option<String> {
        let out = self.lower_expr_rec(e, allow_prime, false)?;
        self.commit_bytes(out)
    }

    pub(in crate::optimize::phase) fn lower_set_pred(&mut self, e: &Expr, allow_prime: bool) -> Option<String> {
        let out = self.lower_set_pred_rec(e, allow_prime, false)?;
        self.commit_bytes(out)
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

    pub(in crate::optimize::phase) fn check_env_snapshot(&self) -> CheckEnv {
        self.check_env.clone()
    }

    pub(in crate::optimize::phase) fn restore_check_env(&mut self, env: CheckEnv) {
        self.check_env = env;
    }

    pub(in crate::optimize::phase) fn apply_positive_fact(&mut self, fact: &Expr) {
        self.totality.apply_positive_fact(fact, false, &mut self.check_env);
    }

    pub(in crate::optimize::phase) fn infer_expr_shape(&self, e: &Expr) -> Shape {
        self.totality.infer_expr_shape(e, false, &self.check_env)
    }

    pub(in crate::optimize::phase) fn push_local_with_shape(&mut self, id: LocalId, shape: Shape) {
        let ak = match &shape {
            Shape::Bool | Shape::Int(_) => AtomKind::Atom,
            Shape::Str { groups: 0, .. } | Shape::Model { groups: 0, .. } => AtomKind::Atom,
            _ => AtomKind::Unknown,
        };
        self.locals.push(Slot::Local(id, ak));
        self.check_env.bind_local(id, shape, None);
    }

    pub(in crate::optimize::phase) fn lower_empty_var_expr(&mut self, e: &Expr) -> Option<String> {
        let len = self.var_map.len();
        let saved_vars = std::mem::replace(&mut self.var_map, vec![None; len]);
        let saved_locals = std::mem::take(&mut self.locals);
        let saved_env = std::mem::take(&mut self.check_env);
        let out = self.lower_expr_rec(e, false, false);
        self.var_map = saved_vars;
        self.locals = saved_locals;
        self.check_env = saved_env;
        self.commit_bytes(out?)
    }

    pub(in crate::optimize::phase) fn atom_id_of(&mut self, key: AtomKey) -> usize {
        self.atom_id(key)
    }

    pub(in crate::optimize::phase) fn mark_group_used(&mut self, mask: GroupMask) {
        self.used_groups |= mask;
    }

    pub(in crate::optimize::phase) fn push_bound_local(&mut self, id: LocalId, set_expr: Option<&Expr>) {
        let ak = set_expr.map_or(AtomKind::Unknown, |s| self.elem_atom_kind(s));
        let (shape, origin) = set_expr.map(|s| self.totality.bound_elem_info(s, false, &self.check_env)).unwrap_or((Shape::Top, None));
        self.locals.push(Slot::Local(id, ak));
        self.check_env.bind_local(id, shape, origin);
    }

    pub(in crate::optimize::phase) fn push_sym_key_local(&mut self, id: LocalId, group_idx: usize) {
        let mask: GroupMask = 1u16 << group_idx;
        let g = &self.groups[group_idx];
        let shape = match g.kind {
            SymGroupKind::Model => {
                let mut mv_type: Option<MvType> = None;
                for k in &g.keys {
                    let t = MvType::of_name(k);
                    mv_type = Some(match mv_type {
                        None => t,
                        Some(prev) if prev == t => prev,
                        Some(_) => MvType::Unknown,
                    });
                }
                Shape::Model { groups: mask, mv_type: mv_type.unwrap_or(MvType::Untyped), unmoved: Some(Shape::empty_str_set()) }
            }
            SymGroupKind::Str => Shape::Str { groups: mask, unmoved: Some(Shape::empty_str_set()) },
            SymGroupKind::Int => Shape::IntKey { groups: mask },
        };
        self.used_groups |= mask;
        self.locals.push(Slot::Local(id, AtomKind::Unknown));
        self.check_env.bind_local(id, shape, None);
    }

    pub(in crate::optimize::phase) fn push_temp_local(&mut self) {
        self.locals.push(Slot::Temp);
    }

    pub(in crate::optimize::phase) fn pop_temp_local(&mut self) {
        self.locals.pop();
    }

    pub(in crate::optimize::phase) fn push_at_local(&mut self) {
        self.locals.push(Slot::At);
    }

    pub(in crate::optimize::phase) fn pop_at_local(&mut self) {
        self.locals.pop();
    }

    pub(in crate::optimize::phase) fn pop_bound_local(&mut self, id: LocalId) {
        self.locals.pop();
        self.check_env.unbind_local(id);
    }

    pub(in crate::optimize::phase) fn lower_witness_bounds(
        &mut self,
        bounds: &[Bound],
        allow_prime: bool,
        skip_local: Option<LocalId>,
    ) -> Option<(Vec<String>, Vec<LocalId>)> {
        let mut doms = Vec::new();
        let mut pushed = Vec::new();
        for b in bounds {
            let BoundVars::Many(ids) = &b.vars else {
                for id in pushed.into_iter().rev() {
                    self.pop_bound_local(id);
                }
                return None;
            };
            for &id in ids {
                if Some(id) == skip_local {
                    continue;
                }
                let Some(dom) = self.lower_set_pred_rec(&b.set, allow_prime, false) else {
                    for pid in pushed.into_iter().rev() {
                        self.pop_bound_local(pid);
                    }
                    return None;
                };
                doms.push(dom);
                self.push_bound_local(id, Some(&b.set));
                pushed.push(id);
            }
        }
        Some((doms, pushed))
    }

    fn lower_form_rec(&mut self, e: &Expr, allow_prime: bool, in_prime: bool, in_action_pos: bool) -> Option<String> {
        self.bump()?;
        match &*e.kind {
            ExprKind::Bool(b) => Some(format!("(Form.truth {b})")),
            ExprKind::And(es) => {
                if es.is_empty() {
                    return Some("(Form.truth true)".to_string());
                }
                let saved = self.check_env.clone();
                let mut acc = self.lower_form_rec(&es[0], allow_prime, in_prime, in_action_pos);
                if acc.is_some() {
                    self.totality.apply_positive_fact(&es[0], in_prime, &mut self.check_env);
                    for item in &es[1..] {
                        match self.lower_form_rec(item, allow_prime, in_prime, in_action_pos) {
                            Some(rhs) => {
                                acc = self.charge(format!("(Form.conj {} {rhs})", acc.unwrap()));
                                if acc.is_none() {
                                    break;
                                }
                                self.totality.apply_positive_fact(item, in_prime, &mut self.check_env);
                            }
                            None => {
                                acc = None;
                                break;
                            }
                        }
                    }
                }
                self.check_env = saved;
                acc
            }
            ExprKind::Or(es) => {
                if es.is_empty() {
                    return Some("(Form.truth false)".to_string());
                }
                let saved = self.check_env.clone();
                let mut acc = self.lower_form_rec(&es[0], allow_prime, in_prime, in_action_pos);
                if acc.is_some() {
                    if !in_action_pos {
                        self.totality.apply_negative_fact(&es[0], in_prime, &mut self.check_env);
                    }
                    for item in &es[1..] {
                        match self.lower_form_rec(item, allow_prime, in_prime, in_action_pos) {
                            Some(rhs) => {
                                acc = self.charge(format!("(Form.disj {} {rhs})", acc.unwrap()));
                                if acc.is_none() {
                                    break;
                                }
                                if !in_action_pos {
                                    self.totality.apply_negative_fact(item, in_prime, &mut self.check_env);
                                }
                            }
                            None => {
                                acc = None;
                                break;
                            }
                        }
                    }
                }
                self.check_env = saved;
                acc
            }
            ExprKind::If { cond, then, els } => {
                let c = self.lower_form_rec(cond, allow_prime, in_prime, false)?;
                let saved = self.check_env.clone();
                self.totality.apply_positive_fact(cond, in_prime, &mut self.check_env);
                let y = self.lower_form_rec(then, allow_prime, in_prime, in_action_pos);
                self.check_env = saved.clone();
                self.totality.apply_negative_fact(cond, in_prime, &mut self.check_env);
                let n = self.lower_form_rec(els, allow_prime, in_prime, in_action_pos);
                self.check_env = saved;
                let (y, n) = (y?, n?);
                self.charge(format!("(Form.ite {c} {y} {n})"))
            }
            ExprKind::Case { arms, other } => {
                let saved = self.check_env.clone();
                let mut lowered_arms = Vec::with_capacity(arms.len());
                for (cond, body) in arms {
                    let c = self.lower_form_rec(cond, allow_prime, in_prime, false);
                    let arm_saved = self.check_env.clone();
                    self.totality.apply_positive_fact(cond, in_prime, &mut self.check_env);
                    let y = self.lower_form_rec(body, allow_prime, in_prime, in_action_pos);
                    self.check_env = arm_saved;
                    self.totality.apply_negative_fact(cond, in_prime, &mut self.check_env);
                    let (Some(c), Some(y)) = (c, y) else {
                        self.check_env = saved;
                        return None;
                    };
                    lowered_arms.push((c, y));
                }
                let base = match other {
                    Some(o) => {
                        let res = self.lower_form_rec(o, allow_prime, in_prime, in_action_pos);
                        self.check_env = saved;
                        res?
                    }
                    None => {
                        let exhausted = !arms.is_empty() && self.check_env.is_unreachable();
                        self.check_env = saved;
                        if !exhausted {
                            return None;
                        }
                        let (last_c, last_y) = lowered_arms.pop()?;
                        self.charge(format!("(Form.ite {last_c} {last_y} {last_y})"))?
                    }
                };
                let mut acc = base;
                for (c, y) in lowered_arms.into_iter().rev() {
                    acc = self.charge(format!("(Form.ite {c} {y} {acc})"))?;
                }
                Some(acc)
            }
            ExprKind::BoxAction { action, sub } => {
                if !allow_prime || in_prime {
                    return None;
                }
                let fa = self.lower_form_rec(action, allow_prime, false, false)?;
                let fu = self.lower_unchanged(sub)?;
                self.charge(format!("(Form.disj {fa} {fu})"))
            }
            ExprKind::AngleAction { action, sub } => {
                if !allow_prime || in_prime {
                    return None;
                }
                let fa = self.lower_form_rec(action, allow_prime, false, false)?;
                let fu = self.lower_unchanged(sub)?;
                self.charge(format!("(Form.conj {fa} (Form.neg {fu}))"))
            }
            ExprKind::Quant { kind, bounds, body } => self.lower_quant(*kind, bounds, body, allow_prime, in_prime, in_action_pos),
            ExprKind::Builtin { op, args } => match (op, args.as_slice()) {
                (B::Not, [a]) => {
                    let inner = self.lower_form_rec(a, allow_prime, in_prime, false)?;
                    Some(format!("(Form.neg {inner})"))
                }
                (B::Implies, [a, b]) => {
                    let fa = self.lower_form_rec(a, allow_prime, in_prime, false)?;
                    let saved = self.check_env.clone();
                    self.totality.apply_positive_fact(a, in_prime, &mut self.check_env);
                    let fb = self.lower_form_rec(b, allow_prime, in_prime, false);
                    self.check_env = saved;
                    let fb = fb?;
                    Some(format!("(Form.impl {fa} {fb})"))
                }
                (B::Equiv, [a, b]) => {
                    let fa = self.lower_form_rec(a, allow_prime, in_prime, false)?;
                    let fb = self.lower_form_rec(b, allow_prime, in_prime, false)?;
                    Some(format!("(Form.iff {fa} {fb})"))
                }
                (B::Eq, [a, b]) => {
                    let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                    let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                    Some(format!("(Form.eq {ea} {eb})"))
                }
                (B::Neq, [a, b]) => {
                    let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                    let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                    Some(format!("(Form.neg (Form.eq {ea} {eb}))"))
                }
                (B::In, [a, s]) => {
                    let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                    let sp = self.lower_set_pred_rec(s, allow_prime, in_prime)?;
                    Some(format!("(Form.mem {ea} {sp})"))
                }
                (B::NotIn, [a, s]) => {
                    let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                    let sp = self.lower_set_pred_rec(s, allow_prime, in_prime)?;
                    Some(format!("(Form.neg (Form.mem {ea} {sp}))"))
                }
                (B::SubsetEq, [a, b]) => {
                    let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                    let sp = self.lower_set_pred_rec(b, allow_prime, in_prime)?;
                    Some(format!("(Form.subsetEq {ea} {sp})"))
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
                    Some(format!("(Form.atomRel {id} [{ea}, {eb}])"))
                }
                (B::IsFiniteSet, [s]) => {
                    let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                    self.charge(format!("(Form.isFiniteSet {es})"))
                }
                (B::IsABag, [b]) => {
                    let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                    self.charge(format!("(Form.isABag {eb})"))
                }
                (B::BagIn, [elem, b]) => {
                    let ee = self.lower_expr_rec(elem, allow_prime, in_prime)?;
                    let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                    self.charge(format!("(Form.bagIn {ee} {eb})"))
                }
                (B::SqSubseteq, [b1, b2]) => {
                    let e1 = self.lower_expr_rec(b1, allow_prime, in_prime)?;
                    let e2 = self.lower_expr_rec(b2, allow_prime, in_prime)?;
                    self.charge(format!("(Form.sqSubseteq {e1} {e2})"))
                }
                (B::IsInjective, [f]) => {
                    let ef = self.lower_expr_rec(f, allow_prime, in_prime)?;
                    Some(format!(
                        "(Form.letBind {ef} (Form.all (SetPred.expr (Expr.domain (Expr.localVar 0))) \
                         (Form.all (SetPred.expr (Expr.domain (Expr.localVar 1))) \
                         (Form.impl (Form.eq (Expr.fnApp (Expr.localVar 2) (Expr.localVar 1)) \
                         (Expr.fnApp (Expr.localVar 2) (Expr.localVar 0))) \
                         (Form.eq (Expr.localVar 1) (Expr.localVar 0))))))"
                    ))
                }
                (B::TLCEval, [a]) => self.lower_form_rec(a, allow_prime, in_prime, in_action_pos),
                (B::Assert, _) => None,
                _ => {
                    let expr = self.lower_expr_rec(e, allow_prime, in_prime)?;
                    Some(format!("(Form.ofExpr {expr})"))
                }
            },
            _ => {
                let expr = self.lower_expr_rec(e, allow_prime, in_prime)?;
                Some(format!("(Form.ofExpr {expr})"))
            }
        }
    }

    pub(super) fn lower_erased_branch(
        &mut self,
        b: &crate::optimize::phase::Branch,
        omitted: &[VarId],
        allow_prime: bool,
    ) -> Option<(Vec<String>, String)> {
        let mut doms = Vec::new();
        let saved = self.check_env.clone();
        let body = self.lower_erased_bounds(&b.bounds, &b.terms, omitted, allow_prime, &mut doms);
        self.check_env = saved;
        let body = self.commit_bytes(body?)?;
        Some((doms, body))
    }

    fn lower_erased_bounds(
        &mut self,
        bounds: &[Bound],
        terms: &[Expr],
        omitted: &[VarId],
        allow_prime: bool,
        doms: &mut Vec<String>,
    ) -> Option<String> {
        if bounds.is_empty() {
            return self.lower_erased_terms(terms, omitted, allow_prime);
        }
        let b = &bounds[0];
        let rest = &bounds[1..];
        match &b.vars {
            BoundVars::Many(ids) => {
                let ak = self.elem_atom_kind(&b.set);
                let (elem_shape, dom_origin) = self.totality.bound_elem_info(&b.set, false, &self.check_env);
                let mut bound_ids = Vec::with_capacity(ids.len());
                let mut ok = true;
                for &id in ids {
                    match self.lower_set_pred_rec(&b.set, allow_prime, false) {
                        Some(dom) => {
                            doms.push(dom);
                            self.locals.push(Slot::Local(id, ak));
                            self.check_env.bind_local(id, elem_shape.clone(), dom_origin.clone());
                            bound_ids.push(id);
                        }
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                let inner = if ok { self.lower_erased_bounds(rest, terms, omitted, allow_prime, doms) } else { None };
                for id in bound_ids.into_iter().rev() {
                    self.locals.pop();
                    self.check_env.unbind_local(id);
                }
                inner
            }
            BoundVars::Tuple(ids) if rest.is_empty() => {
                let elem_shapes = self.totality.prove_tuple_set_arity(&b.set, ids.len(), false, &self.check_env)?;
                let dom = self.lower_set_pred_rec(&b.set, allow_prime, false)?;
                doms.push(dom);
                self.locals.push(Slot::Temp);
                let body = self.bind_tuple_for_form(ids, &elem_shapes, 0, |ctx| ctx.lower_erased_terms(terms, omitted, allow_prime));
                self.locals.pop();
                body
            }
            BoundVars::Tuple(_) => None,
        }
    }

    fn lower_erased_terms(&mut self, terms: &[Expr], omitted: &[VarId], allow_prime: bool) -> Option<String> {
        let mut acc: Option<String> = None;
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
                Some(prev) => self.charge(format!("(Form.conj {prev} {lowered})"))?,
            });
            self.totality.apply_positive_fact(term, false, &mut self.check_env);
        }
        Some(acc.unwrap_or_else(|| "(Form.truth true)".to_string()))
    }

    fn lower_unchanged_frame(&mut self, arg: &Expr, omitted: &[VarId]) -> Option<String> {
        match &*arg.kind {
            ExprKind::Var(v) if omitted.contains(v) => Some("(Form.truth true)".to_string()),
            ExprKind::Var(v) => {
                let idx = self.var_lean_idx(*v)?;
                let vt = self.state_var_term(idx);
                Some(format!("(Form.eq (Expr.primeVar {vt}) (Expr.var {vt}))"))
            }
            ExprKind::Tuple(es) => {
                let mut acc: Option<String> = None;
                for item in es {
                    let rhs = self.lower_unchanged_frame(item, omitted)?;
                    if rhs == "(Form.truth true)" {
                        continue;
                    }
                    acc = Some(match acc {
                        None => rhs,
                        Some(prev) => format!("(Form.conj {prev} {rhs})"),
                    });
                }
                Some(acc.unwrap_or_else(|| "(Form.truth true)".to_string()))
            }
            _ => self.lower_unchanged(arg),
        }
    }

    fn lower_unchanged(&mut self, arg: &Expr) -> Option<String> {
        match &*arg.kind {
            ExprKind::Var(v) => {
                let idx = self.var_lean_idx(*v)?;
                let vt = self.state_var_term(idx);
                Some(format!("(Form.eq (Expr.primeVar {vt}) (Expr.var {vt}))"))
            }
            ExprKind::Tuple(es) => {
                if es.is_empty() {
                    return Some("(Form.truth true)".to_string());
                }
                let mut acc = self.lower_unchanged(&es[0])?;
                for item in &es[1..] {
                    let rhs = self.lower_unchanged(item)?;
                    acc = format!("(Form.conj {acc} {rhs})");
                }
                Some(acc)
            }
            _ => {
                let lhs = self.lower_expr_rec(arg, true, true)?;
                let rhs = self.lower_expr_rec(arg, true, false)?;
                Some(format!("(Form.eq {lhs} {rhs})"))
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
    ) -> Option<String> {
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
            self.in_verified_quant = true;
            let res = self.lower_quant_with_eager_bounds(kind, bounds, body, allow_prime, in_prime, body_action_pos, None);
            self.in_verified_quant = false;
            return res;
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
    ) -> Option<String> {
        if self.check_env.is_partial_key_free() && bounds.len() >= 2 {
            let mut hoisted_exprs = Vec::with_capacity(bounds.len());
            let mut hoisted_slots = Vec::with_capacity(bounds.len());
            let mut all_expr = true;
            for b in bounds {
                if let Some(e) = self.lower_expr_rec(&b.set, allow_prime, in_prime) {
                    hoisted_exprs.push(e);
                    self.locals.push(Slot::Temp);
                    hoisted_slots.push(self.locals.len() - 1);
                } else {
                    all_expr = false;
                    break;
                }
            }
            if all_expr {
                let inner =
                    self.lower_quant_inner(kind, bounds, body, allow_prime, in_prime, in_action_pos, Some(&hoisted_slots), init_plan);
                for _ in 0..hoisted_slots.len() {
                    self.locals.pop();
                }
                let mut acc = inner?;
                for e in hoisted_exprs.into_iter().rev() {
                    acc = self.charge(format!("(Form.letBind {e} {acc})"))?;
                }
                return Some(acc);
            }
            for _ in 0..hoisted_slots.len() {
                self.locals.pop();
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
    ) -> Option<String> {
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
        let ctor = match kind {
            QuantKind::Forall => "Form.all",
            QuantKind::Exists => "Form.some",
        };
        match &b.vars {
            BoundVars::Many(ids) => {
                let ak = self.elem_atom_kind(&b.set);
                let (elem_shape, dom_origin) = self.totality.bound_elem_info(&b.set, in_prime, &self.check_env);
                let saved_partial = self.check_env.is_partial_key_free();
                let mut doms = Vec::with_capacity(ids.len());
                let mut bound_ids = Vec::with_capacity(ids.len());
                let mut ok = true;
                for &id in ids {
                    let dom_opt = match hoisted_slot {
                        Some(slot) => {
                            let depth = self.locals.len() - 1 - slot;
                            self.charge(format!("(SetPred.expr (Expr.localVar {depth}))"))
                        }
                        None => self.lower_set_pred_rec(&b.set, allow_prime, in_prime),
                    };
                    match dom_opt {
                        Some(dom) => {
                            doms.push(dom);
                            self.locals.push(Slot::Local(id, ak));
                            self.check_env.bind_local(id, elem_shape.clone(), dom_origin.clone());
                            bound_ids.push(id);
                        }
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !in_action_pos && !self.totality.is_shape_key_free(&elem_shape) {
                    self.check_env.set_partial_key_free(false);
                }
                let inner = if ok {
                    self.lower_quant_inner(kind, rest, body, allow_prime, in_prime, in_action_pos, rest_hoisted, init_plan)
                } else {
                    None
                };
                self.check_env.set_partial_key_free(saved_partial);
                for id in bound_ids.into_iter().rev() {
                    self.locals.pop();
                    self.check_env.unbind_local(id);
                }
                let mut acc = inner?;
                for dom in doms.into_iter().rev() {
                    acc = self.charge(format!("({ctor} {dom} {acc})"))?;
                }
                Some(acc)
            }
            BoundVars::Tuple(ids) => {
                let elem_shapes = self.totality.prove_tuple_set_arity(&b.set, ids.len(), in_prime, &self.check_env)?;
                let dom = match hoisted_slot {
                    Some(slot) => {
                        let depth = self.locals.len() - 1 - slot;
                        self.charge(format!("(SetPred.expr (Expr.localVar {depth}))"))?
                    }
                    None => self.lower_set_pred_rec(&b.set, allow_prime, in_prime)?,
                };
                let saved_partial = self.check_env.is_partial_key_free();
                if !in_action_pos && !elem_shapes.iter().all(|s| self.totality.is_shape_key_free(s)) {
                    self.check_env.set_partial_key_free(false);
                }
                self.locals.push(Slot::Temp);
                let inner = self.bind_tuple_for_form(ids, &elem_shapes, 0, |ctx| {
                    ctx.lower_quant_inner(kind, rest, body, allow_prime, in_prime, in_action_pos, rest_hoisted, init_plan)
                });
                self.locals.pop();
                self.check_env.set_partial_key_free(saved_partial);
                let inner = inner?;
                self.charge(format!("({ctor} {dom} {inner})"))
            }
        }
    }

    fn bind_tuple_for_form<F>(&mut self, ids: &[LocalId], elem_shapes: &[Shape], tuple_depth: usize, f: F) -> Option<String>
    where
        F: FnOnce(&mut Self) -> Option<String>,
    {
        if ids.is_empty() {
            return f(self);
        }
        self.bind_tuple_form_step(ids, elem_shapes, 0, tuple_depth, f)
    }

    fn bind_tuple_form_step<F>(&mut self, ids: &[LocalId], elem_shapes: &[Shape], idx: usize, tuple_depth: usize, f: F) -> Option<String>
    where
        F: FnOnce(&mut Self) -> Option<String>,
    {
        if idx == ids.len() {
            return f(self);
        }
        let one_based = self.int_expr((idx + 1) as i128);
        let proj = format!("(Expr.fnApp (Expr.localVar {tuple_depth}) {one_based})");
        self.locals.push(Slot::Local(ids[idx], AtomKind::Unknown));
        self.check_env.bind_local(ids[idx], elem_shapes[idx].clone(), None);
        let body = self.bind_tuple_form_step(ids, elem_shapes, idx + 1, tuple_depth + 1, f);
        self.locals.pop();
        self.check_env.unbind_local(ids[idx]);
        let body = body?;
        self.charge(format!("(Form.letBind {proj} {body})"))
    }

    fn bind_tuple_expr_step<F>(&mut self, ids: &[LocalId], elem_shapes: &[Shape], idx: usize, tuple_depth: usize, f: F) -> Option<String>
    where
        F: FnOnce(&mut Self) -> Option<String>,
    {
        if idx == ids.len() {
            return f(self);
        }
        let one_based = self.int_expr((idx + 1) as i128);
        let proj = format!("(Expr.fnApp (Expr.localVar {tuple_depth}) {one_based})");
        self.locals.push(Slot::Local(ids[idx], AtomKind::Unknown));
        self.check_env.bind_local(ids[idx], elem_shapes[idx].clone(), None);
        let body = self.bind_tuple_expr_step(ids, elem_shapes, idx + 1, tuple_depth + 1, f);
        self.locals.pop();
        self.check_env.unbind_local(ids[idx]);
        let body = body?;
        self.charge(format!("(Expr.letBind {proj} {body})"))
    }

    fn lower_set_pred_rec(&mut self, e: &Expr, allow_prime: bool, in_prime: bool) -> Option<String> {
        if let Some(s) = self.lower_set_pred_rec_inner(e, allow_prime, in_prime) {
            return Some(s);
        }
        let expr = self.try_lower_subgroup_const(e, false)?;
        Some(format!("(SetPred.expr {expr})"))
    }

    fn lower_set_pred_rec_inner(&mut self, e: &Expr, allow_prime: bool, in_prime: bool) -> Option<String> {
        self.bump()?;
        match &*e.kind {
            ExprKind::Const(cid) => {
                let val = *self.consts.get(cid)?;
                if let Some((mask, fixed)) = self.try_group_set(val) {
                    if fixed.is_empty() && mask != 0 {
                        self.used_groups |= mask;
                        let m = self.mask_lean(mask);
                        return Some(format!("(SetPred.group {m})"));
                    }
                }
                let expr = self.lower_cfg_value(val)?;
                Some(format!("(SetPred.expr {expr})"))
            }
            ExprKind::CfgLiteral(val) => {
                if let Some((mask, fixed)) = self.try_group_set(val) {
                    if fixed.is_empty() && mask != 0 {
                        self.used_groups |= mask;
                        let m = self.mask_lean(mask);
                        return Some(format!("(SetPred.group {m})"));
                    }
                }
                let expr = self.lower_cfg_value(val)?;
                Some(format!("(SetPred.expr {expr})"))
            }
            ExprKind::SetEnum(es) => {
                if let Some(cfg_set) = self.try_const_set_enum(es) {
                    if let Some((mask, fixed)) = self.try_group_set(&cfg_set) {
                        if mask != 0 {
                            if fixed.is_empty() {
                                self.used_groups |= mask;
                                let m = self.mask_lean(mask);
                                return Some(format!("(SetPred.group {m})"));
                            }
                            let expr = self.lower_cfg_value(&cfg_set)?;
                            return Some(format!("(SetPred.expr {expr})"));
                        }
                    }
                    if let CfgValue::Set(elems) = &cfg_set {
                        if let Some(ksub) = self.try_symmetric_k_subsets(elems) {
                            return Some(format!("(SetPred.expr {ksub})"));
                        }
                    }
                }
                if self.subgroup_generators.is_some() && self.int_groups_mask() != 0 {
                    if let Some(expr) = self.try_lower_subgroup_const(e, true) {
                        return Some(format!("(SetPred.expr {expr})"));
                    }
                }
                let items: Vec<_> = es.iter().map(|x| self.lower_expr_rec(x, allow_prime, in_prime)).collect::<Option<_>>()?;
                Some(format!("(SetPred.enum [{}])", items.join(", ")))
            }
            ExprKind::SetFilter { bound, pred } => {
                let dom = self.lower_set_pred_rec(&bound.set, allow_prime, in_prime)?;
                match &bound.vars {
                    BoundVars::Many(ids) if ids.len() == 1 => {
                        let ak = self.elem_atom_kind(&bound.set);
                        let (elem_shape, dom_origin) = self.totality.bound_elem_info(&bound.set, in_prime, &self.check_env);
                        self.locals.push(Slot::Local(ids[0], ak));
                        self.check_env.bind_local(ids[0], elem_shape, dom_origin);
                        let f = self.lower_form_rec(pred, allow_prime, in_prime, false);
                        self.locals.pop();
                        self.check_env.unbind_local(ids[0]);
                        let f = f?;
                        self.charge(format!("(SetPred.filter {dom} {f})"))
                    }
                    BoundVars::Tuple(ids) => {
                        let elem_shapes = self.totality.prove_tuple_set_arity(&bound.set, ids.len(), in_prime, &self.check_env)?;
                        self.locals.push(Slot::Temp);
                        let f =
                            self.bind_tuple_for_form(ids, &elem_shapes, 0, |ctx| ctx.lower_form_rec(pred, allow_prime, in_prime, false));
                        self.locals.pop();
                        let f = f?;
                        self.charge(format!("(SetPred.filter {dom} {f})"))
                    }
                    _ => None,
                }
            }
            ExprKind::FnSet { domain, range } => {
                let d = self.lower_set_pred_rec(domain, allow_prime, in_prime)?;
                let r = self.lower_set_pred_rec(range, allow_prime, in_prime)?;
                Some(format!("(SetPred.fnSet {d} {r})"))
            }
            ExprKind::RecordSet(fields) => {
                let mut pairs = Vec::with_capacity(fields.len());
                for (name, set) in fields {
                    let fid = self.str_atom_id(name)?;
                    let sp = self.lower_set_pred_rec(set, allow_prime, in_prime)?;
                    pairs.push(format!("({fid}, {sp})"));
                }
                Some(format!("(SetPred.recSet [{}])", pairs.join(", ")))
            }
            ExprKind::Builtin { op, args } => match (op, args.as_slice()) {
                (B::Nat, []) => {
                    let id = self.atom_pred_id("Nat");
                    Some(format!("(SetPred.atomPred {id})"))
                }
                (B::Int, []) => {
                    let id = self.atom_pred_id("Int");
                    Some(format!("(SetPred.atomPred {id})"))
                }
                (B::StringSet, []) => {
                    let id = self.atom_pred_id("STRING");
                    let str_mask = self.str_groups_mask();
                    if str_mask != 0 {
                        let m = self.mask_lean(str_mask);
                        Some(format!("(SetPred.cup (SetPred.atomPred {id}) (SetPred.group {m}))"))
                    } else {
                        Some(format!("(SetPred.atomPred {id})"))
                    }
                }
                (B::Boolean, []) => {
                    let t = self.atom_id(AtomKey::Bool(true));
                    let f = self.atom_id(AtomKey::Bool(false));
                    Some(format!("(SetPred.enum [(Expr.atom {t}), (Expr.atom {f})])"))
                }
                (B::Subset, [s]) => {
                    let inner = self.lower_set_pred_rec(s, allow_prime, in_prime)?;
                    Some(format!("(SetPred.subset {inner})"))
                }
                (B::KSubset, [k, s]) => {
                    let inner = self.lower_set_pred_rec(s, allow_prime, in_prime)?;
                    self.locals.push(Slot::Temp);
                    let ek = self.lower_expr_rec(k, allow_prime, in_prime);
                    self.locals.pop();
                    let ek = ek?;
                    Some(format!("(SetPred.filter (SetPred.subset {inner}) (Form.eq (Expr.card (Expr.localVar 0)) {ek}))"))
                }
                (B::Seq, [s]) => {
                    let inner = self.lower_set_pred_rec(s, allow_prime, in_prime)?;
                    Some(format!("(SetPred.seq {inner})"))
                }
                (B::Cup, [a, b]) => {
                    let sa = self.lower_set_pred_rec(a, allow_prime, in_prime)?;
                    let sb = self.lower_set_pred_rec(b, allow_prime, in_prime)?;
                    Some(format!("(SetPred.cup {sa} {sb})"))
                }
                (B::Cap, [a, b]) => {
                    let sa = self.lower_set_pred_rec(a, allow_prime, in_prime)?;
                    let sb = self.lower_set_pred_rec(b, allow_prime, in_prime)?;
                    Some(format!("(SetPred.cap {sa} {sb})"))
                }
                (B::SetMinus, [a, b]) => {
                    let sa = self.lower_set_pred_rec(a, allow_prime, in_prime)?;
                    let sb = self.lower_set_pred_rec(b, allow_prime, in_prime)?;
                    Some(format!("(SetPred.diff {sa} {sb})"))
                }
                (B::Times, ds) if !ds.is_empty() => {
                    let ps: Vec<_> = ds.iter().map(|d| self.lower_set_pred_rec(d, allow_prime, in_prime)).collect::<Option<_>>()?;
                    Some(format!("(SetPred.times [{}])", ps.join(", ")))
                }
                (B::TLCEval, [a]) => self.lower_set_pred_rec(a, allow_prime, in_prime),
                _ => {
                    let expr = self.lower_expr_rec(e, allow_prime, in_prime)?;
                    Some(format!("(SetPred.expr {expr})"))
                }
            },
            _ => {
                let expr = self.lower_expr_rec(e, allow_prime, in_prime)?;
                Some(format!("(SetPred.expr {expr})"))
            }
        }
    }
}
