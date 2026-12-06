//! Lowering of normalized `Init`, `Next`, and `CheckSpec` expressions into the
//! `KeyedFdChooseCertificate` IR, enforcing strict key-freeness on all leaves.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, visit, Program};
use tlx_front::cfg::Config;

use super::super::super::{
    domain::{Atom, Domains},
    expr_alpha_eq,
    sym_groups::{GroupInfo, GroupMask},
    sym_norm::{classify_ac_op, is_chooses_first_lambda, AcOpKind},
    variable, Branch,
};
use super::super::domain_infer::{collect_primed_vars, exact_k_subset_family, expr_has_choose};
use super::ir::*;
use super::lower_expr::{
    extract_except_indices, extract_set_minus_consts, find_msg_tag_eq_in_expr, is_fd_source_guard, is_var_identity_eq,
    unwrap_unchanged_vars,
};
use super::schema::{
    expr_group_mask, extract_const_atom, match_chained_var_app, match_msg_insert, ConstAtom, ConstPool, FdSchema, FdVarKind,
    KeyedMapSchema, MapEntrySchema, MsgSetSchema, MsgVariantSchema,
};

/// Lexical environment mapping HIR `LocalId`s to `KeyedFdChooseRule` `FDEnv` slots.
#[derive(Clone, Default)]
pub(super) struct LowerEnv {
    /// Stack of bound sym-key locals (push-order: newest at end; de Bruijn index = `len - 1 - pos`).
    pub(super) keys: Vec<(LocalId, GroupMask)>,
    /// Stack of bound k-subset locals (newest at end; de Bruijn index = `len - 1 - pos`).
    pub(super) subsets: Vec<(LocalId, GroupMask)>,
    /// Bound message locals in exact Lean `env.msgs` index order!
    pub(super) msgs: Vec<(LocalId, usize, Option<usize>)>,
    /// Bound data locals in exact Lean `env.datas` index order (`0` = top of stack).
    pub(super) datas: Vec<LocalId>,
    /// Bound value locals in exact Lean `env.vals` index order (`0` = top of stack).
    pub(super) vals: Vec<LocalId>,
    /// Key-free witness / quantified locals allowed inside leaf specs.
    pub(super) free_locals: BTreeSet<LocalId>,
    /// Hoisted extremum expressions mapped to their `localData` index (relative to `env.datas` length at hoist time).
    pub(super) hoisted_extremums: Vec<(Expr, usize)>,
}

impl LowerEnv {
    pub(super) fn key_index(&self, l: LocalId) -> Option<(usize, GroupMask)> {
        let pos = self.keys.iter().rposition(|(id, _)| *id == l)?;
        Some((self.keys.len() - 1 - pos, self.keys[pos].1))
    }

    pub(super) fn subset_index(&self, l: LocalId) -> Option<(usize, GroupMask)> {
        let pos = self.subsets.iter().rposition(|(id, _)| *id == l)?;
        Some((self.subsets.len() - 1 - pos, self.subsets[pos].1))
    }

    pub(super) fn msg_index(&self, l: LocalId) -> Option<(usize, usize, Option<usize>)> {
        let pos = self.msgs.iter().position(|(id, _, _)| *id == l)?;
        Some((pos, self.msgs[pos].1, self.msgs[pos].2))
    }

    pub(super) fn data_index(&self, l: LocalId) -> Option<usize> {
        self.datas.iter().position(|id| *id == l)
    }

    pub(super) fn push_key(&self, l: LocalId, mask: GroupMask) -> Self {
        let mut next = self.clone();
        next.keys.push((l, mask));
        next
    }

    pub(super) fn push_subset(&self, l: LocalId, mask: GroupMask) -> Self {
        let mut next = self.clone();
        next.subsets.push((l, mask));
        next
    }

    pub(super) fn push_msg(&self, l: LocalId, ms_id: usize, tag_hint: Option<usize>) -> Self {
        let mut next = self.clone();
        next.msgs.insert(0, (l, ms_id, tag_hint));
        next
    }

    pub(super) fn push_data(&self, l: LocalId) -> Self {
        let mut next = self.clone();
        next.datas.insert(0, l);
        for (_, idx) in &mut next.hoisted_extremums {
            *idx += 1;
        }
        next
    }

    pub(super) fn push_val(&self, l: LocalId) -> Self {
        let mut next = self.clone();
        next.vals.insert(0, l);
        next
    }

    pub(super) fn push_free(&self, l: LocalId) -> Self {
        let mut next = self.clone();
        next.free_locals.insert(l);
        next
    }

    pub(super) fn find_hoisted_extremum(&self, e: &Expr) -> Option<usize> {
        self.hoisted_extremums.iter().find(|(ex, _)| expr_alpha_eq(ex, e)).map(|(_, idx)| *idx)
    }
}

/// Maximum cumulative number of `BindData` quantifier unrollings permitted across a
/// single `KeyedFdChooseCertificate` lowering pass before declining certification.
pub(super) const MAX_FINITE_QUANT_EXPANSIONS: usize = 256;

pub(super) struct FdLowerer<'a> {
    pub(super) program: &'a Program,
    pub(super) cfg: &'a Config,
    pub(super) domains: &'a Domains,
    pub(super) groups: &'a [GroupInfo],
    pub(super) all_keys: &'a BTreeSet<Atom>,
    pub(super) schema: &'a FdSchema,
    pub(super) consts: ConstPool,
    pub(super) atoms: Vec<String>,
    atom_idx: HashMap<String, usize>,
    atom_exprs: Vec<(Expr, usize)>,
    pub(super) used_choose: bool,
    pub(super) next_init_meta: usize,
    pub(super) finite_quant_expansions: usize,
}

impl<'a> FdLowerer<'a> {
    pub(super) fn new(
        program: &'a Program,
        cfg: &'a Config,
        domains: &'a Domains,
        groups: &'a [GroupInfo],
        all_keys: &'a BTreeSet<Atom>,
        schema: &'a FdSchema,
    ) -> Self {
        Self {
            program,
            cfg,
            domains,
            groups,
            all_keys,
            schema,
            consts: ConstPool::default(),
            atoms: Vec::new(),
            atom_idx: HashMap::new(),
            atom_exprs: Vec::new(),
            used_choose: false,
            next_init_meta: 0,
            finite_quant_expansions: 0,
        }
    }

    fn intern_atom(&mut self, desc: String) -> usize {
        if let Some(&id) = self.atom_idx.get(&desc) {
            return id;
        }
        let id = self.atoms.len();
        self.atoms.push(desc.clone());
        self.atom_idx.insert(desc, id);
        id
    }

    pub(super) fn intern_expr_atom(&mut self, e: &Expr) -> usize {
        if let Some(&(_, id)) = self.atom_exprs.iter().find(|(prev, _)| expr_alpha_eq(prev, e)) {
            return id;
        }
        let id = self.atoms.len();
        self.atoms.push(format!("{e:#?}"));
        self.atom_exprs.push((e.clone(), id));
        id
    }

    /// Lower a single `Init` branch into `FdInitBranch`.
    pub(super) fn lower_init_branch(&mut self, ib: &Branch) -> Option<FdInitBranch> {
        if !ib.bounds.is_empty() {
            return None;
        }
        let mut map_inits: Vec<Option<MapInitSpec>> = vec![None; self.schema.maps.len()];
        let mut msg_empty = vec![false; self.schema.msg_sets.len()];
        for t in &ib.terms {
            if expr_has_choose(t) {
                return None;
            }
            let ExprKind::Builtin { op: B::Eq, args } = &*t.kind else {
                // Allow pure key-free core constraints.
                if self.expr_is_core_key_free(t) {
                    continue;
                }
                return None;
            };
            let [lhs, rhs] = args.as_slice() else { return None };
            let (var, val) = if let Some(v) = variable(lhs, false) {
                (v, rhs)
            } else if let Some(v) = variable(rhs, false) {
                (v, lhs)
            } else if self.expr_is_core_key_free(t) {
                continue;
            } else {
                return None;
            };
            match self.schema.vars[var.idx()] {
                FdVarKind::Core => {
                    if !self.expr_is_core_key_free(val) {
                        return None;
                    }
                }
                FdVarKind::MsgSet(ms_id) => {
                    if matches!(&*val.kind, ExprKind::SetEnum(es) if es.is_empty()) {
                        msg_empty[ms_id] = true;
                    } else {
                        return None;
                    }
                }
                FdVarKind::KeyedMap(map_id) => {
                    let map = &self.schema.maps[map_id];
                    let body = self.peel_const_fn_construct(val, &map.key_masks)?;
                    let spec = self.lower_map_init_body(map, body)?;
                    map_inits[map_id] = Some(spec);
                }
            }
        }
        let map_inits = map_inits.into_iter().collect::<Option<Vec<_>>>()?;
        if msg_empty.iter().any(|&e| !e) {
            return None;
        }
        Some(FdInitBranch { map_inits, msg_empty })
    }

    fn peel_const_fn_construct<'b>(&self, mut expr: &'b Expr, masks: &[GroupMask]) -> Option<&'b Expr> {
        let mut bound_locals = BTreeSet::new();
        for &expected_mask in masks {
            let ExprKind::FnConstruct { bounds, body } = &*expr.kind else {
                return None;
            };
            let [b] = bounds.as_slice() else { return None };
            let BoundVars::Many(vs) = &b.vars else { return None };
            let [loc] = vs.as_slice() else { return None };
            let m = expr_group_mask(self.domains, self.groups, self.all_keys, &b.set)?;
            if m != expected_mask {
                return None;
            }
            bound_locals.insert(*loc);
            expr = body;
        }
        // Body must not depend on any bound key local or moved key.
        if self.expr_mentions_any_local(expr, &bound_locals) || !self.expr_is_core_key_free(expr) {
            return None;
        }
        Some(expr)
    }

    fn lower_map_init_body(&mut self, map: &KeyedMapSchema, body: &Expr) -> Option<MapInitSpec> {
        let init_meta_id = self.next_init_meta;
        self.next_init_meta += 1;
        match &map.entry {
            MapEntrySchema::Scalar => {
                let ca = extract_const_atom(body)?;
                let init_val_id = self.consts.intern_val(ca);
                Some(MapInitSpec { init_data_ids: Vec::new(), init_val_id, init_meta_id })
            }
            MapEntrySchema::Record { tracked_data_fields, tracked_val_field, .. } => {
                let ExprKind::Record(fields) = &*body.kind else {
                    return None;
                };
                let mut init_data_ids = Vec::with_capacity(tracked_data_fields.len());
                for df in tracked_data_fields {
                    let (_, fe) = fields.iter().find(|(k, _)| k == df)?;
                    let ca = extract_const_atom(fe)?;
                    init_data_ids.push(self.consts.intern_data(ca));
                }
                let init_val_id = if let Some(vf) = tracked_val_field {
                    let (_, fe) = fields.iter().find(|(k, _)| k == vf)?;
                    let ca = extract_const_atom(fe)?;
                    self.consts.intern_val(ca)
                } else {
                    self.consts.intern_val(ConstAtom::Int(0))
                };
                Some(MapInitSpec { init_data_ids, init_val_id, init_meta_id })
            }
        }
    }

    /// Lower a single `Next` branch into `FdStepBranch`.
    pub(super) fn lower_step_branch(&mut self, sb: &Branch) -> Option<FdStepBranch> {
        let (env, k_subsets, msg_binders, mut pre_guards, key_debug, bound_data_neqs) = self.bind_step_locals(sb)?;

        let mut guard_terms = Vec::new();
        let mut primed_terms = Vec::new();
        for t in &sb.terms {
            let mut pvars = BTreeSet::new();
            collect_primed_vars(t, false, &mut pvars);
            if pvars.is_empty() {
                guard_terms.push(t);
            } else {
                primed_terms.push((t, pvars));
            }
        }

        let mut raw_extremums: Vec<Expr> = Vec::new();
        for t in &sb.terms {
            self.collect_extremum_exprs(t, &env, &mut raw_extremums);
        }
        let mut extremums = Vec::new();
        for ex in &raw_extremums {
            extremums.push(self.lower_extremum_bind(ex, &env)?);
        }
        let mut env1 = env.clone();
        let n_ext = raw_extremums.len();
        for (k, ex) in raw_extremums.into_iter().enumerate() {
            env1.hoisted_extremums.push((ex, n_ext - 1 - k));
        }

        let mut mid_guards = Vec::new();
        for (v, ca) in bound_data_neqs {
            let cid = self.consts.intern_data(ca);
            let spec = self.lower_leaf_spec(&Expr::new(ExprKind::Local(v), Span::default()), &env1)?;
            mid_guards.push(FdPureTest::DataNeqConst(FdDataRef::Leaf(spec), cid));
        }

        let mut post_guards = Vec::new();
        for t in guard_terms {
            if expr_has_choose(t) && !self.expr_only_has_hoisted_extremums(t, &env1) {
                post_guards.push(self.lower_choice_test(t, &env1)?);
            } else if self.expr_mentions_hoisted_extremum(t, &env1) {
                mid_guards.push(self.lower_pure_test(t, &env1)?);
            } else {
                let pt = self.lower_pure_test(t, &env)?;
                if !extremums.is_empty() && is_fd_source_guard(&pt) {
                    mid_guards.push(self.lower_pure_test(t, &env1)?);
                }
                pre_guards.push(pt);
            }
        }

        let (map_writes, msg_steps) = self.lower_primed_updates(&primed_terms, &env1)?;

        Some(FdStepBranch {
            k_subsets,
            msg_binders,
            pre_guard: FdPureTest::conj_all(pre_guards),
            extremums,
            mid_guard: FdPureTest::conj_all(mid_guards),
            post_guard: FdChoiceTest::conj_all(post_guards),
            map_writes,
            msg_steps,
            key_debug: key_debug.join(", "),
        })
    }

    #[allow(clippy::type_complexity)]
    fn bind_step_locals(
        &self,
        sb: &Branch,
    ) -> Option<(LowerEnv, Vec<(GroupMask, usize)>, Vec<usize>, Vec<FdPureTest>, Vec<String>, Vec<(LocalId, ConstAtom)>)> {
        let mut env = LowerEnv::default();
        let mut k_subsets: Vec<(GroupMask, usize)> = Vec::new();
        let mut msg_binders: Vec<usize> = Vec::new();
        let mut key_debug = Vec::new();
        let mut bound_data_neqs: Vec<(LocalId, ConstAtom)> = Vec::new();

        for b in &sb.bounds {
            let BoundVars::Many(vs) = &b.vars else { return None };
            if let Some(mask) = expr_group_mask(self.domains, self.groups, self.all_keys, &b.set) {
                for &v in vs {
                    env = env.push_key(v, mask);
                    key_debug.push(format!("{v:?}:group({mask:#x})"));
                }
            } else if let Some((mask, card)) = exact_k_subset_family(self.program, self.cfg, &b.set, self.groups) {
                for &v in vs {
                    env = env.push_subset(v, mask);
                    k_subsets.push((mask, card));
                    key_debug.push(format!("{v:?}:ksubset({mask:#x},{card})"));
                }
            } else if let Some(mv) = variable(&b.set, false) {
                let ms = self.schema.msg_set_for_var(mv)?;
                for &v in vs {
                    let pos = msg_binders.len();
                    msg_binders.push(ms.msg_id);
                    let tag_hint = self.infer_msg_local_tag_hint(v, ms, &sb.terms);
                    env.msgs.push((v, ms.msg_id, tag_hint));
                    key_debug.push(format!("{v:?}:msg({},{pos})", ms.msg_id));
                }
            } else if self.expr_is_core_key_free(&b.set) {
                let excluded = extract_set_minus_consts(&b.set);
                for &v in vs {
                    env = env.push_free(v);
                    for ca in &excluded {
                        bound_data_neqs.push((v, ca.clone()));
                    }
                }
            } else {
                return None;
            }
        }
        // Resolve every bound-key membership guard against the completed key environment
        // (`env.keys` is De Bruijn indexed from the top of the stack).
        let pre_guards: Vec<FdPureTest> = env
            .keys
            .iter()
            .enumerate()
            .map(|(pos, &(_, mask))| FdPureTest::InGroup(FdKeyRef::Bound(env.keys.len() - 1 - pos), mask))
            .collect();
        k_subsets.reverse();
        Some((env, k_subsets, msg_binders, pre_guards, key_debug, bound_data_neqs))
    }

    fn lower_primed_updates(
        &mut self,
        primed_terms: &[(&Expr, BTreeSet<VarId>)],
        env1: &LowerEnv,
    ) -> Option<(Vec<FdMapWrite>, Vec<FdMsgStep>)> {
        let mut map_writes = Vec::new();
        let mut msg_steps: Vec<Option<FdMsgStep>> = vec![None; self.schema.msg_sets.len()];
        let mut map_touched = vec![false; self.schema.maps.len()];

        for (t, pvars) in primed_terms {
            if let Some(unch) = unwrap_unchanged_vars(t) {
                for v in unch {
                    match self.schema.vars[v.idx()] {
                        FdVarKind::Core => {}
                        FdVarKind::KeyedMap(mid) => {
                            if map_touched[mid] {
                                return None;
                            }
                            map_touched[mid] = true;
                        }
                        FdVarKind::MsgSet(ms_id) => {
                            if msg_steps[ms_id].is_some() {
                                return None;
                            }
                            msg_steps[ms_id] = Some(FdMsgStep::Keep);
                        }
                    }
                }
                continue;
            }
            if let Some((mv, rec)) = match_msg_insert(t) {
                let ms = self.schema.msg_set_for_var(mv)?;
                if msg_steps[ms.msg_id].is_some() {
                    return None;
                }
                msg_steps[ms.msg_id] = Some(self.lower_msg_insert(ms, rec, env1)?);
                continue;
            }
            if pvars.len() != 1 {
                return None;
            }
            let v = *pvars.iter().next().unwrap();
            match self.schema.vars[v.idx()] {
                FdVarKind::Core => {
                    if expr_has_choose(t) || !self.expr_is_core_key_free_in_env(t, env1) {
                        return None;
                    }
                }
                FdVarKind::KeyedMap(mid) => {
                    if map_touched[mid] {
                        return None;
                    }
                    map_touched[mid] = true;
                    map_writes.extend(self.lower_map_update(&self.schema.maps[mid], t, env1)?);
                }
                FdVarKind::MsgSet(ms_id) => {
                    if is_var_identity_eq(t, v) && msg_steps[ms_id].is_none() {
                        msg_steps[ms_id] = Some(FdMsgStep::Keep);
                    } else {
                        return None;
                    }
                }
            }
        }

        if map_touched.iter().any(|&x| !x) {
            return None;
        }
        Some((map_writes, msg_steps.into_iter().collect::<Option<Vec<_>>>()?))
    }

    /// Lower a slice of observation/constraint expressions into one `FdChoiceTest`.
    pub(super) fn lower_choice_tests(&mut self, exprs: &[Expr]) -> Option<FdChoiceTest> {
        let env = LowerEnv::default();
        let mut out = Vec::with_capacity(exprs.len());
        for e in exprs {
            out.push(self.lower_choice_test(e, &env)?);
        }
        Some(FdChoiceTest::conj_all(out))
    }

    /// Lower a slice of action observation/constraint expressions (choice-free) into one `FdPureTest`.
    pub(super) fn lower_pure_tests(&mut self, exprs: &[Expr]) -> Option<FdPureTest> {
        let env = LowerEnv::default();
        let mut out = Vec::with_capacity(exprs.len());
        for e in exprs {
            if expr_has_choose(e) {
                return None;
            }
            out.push(self.lower_pure_test(e, &env)?);
        }
        Some(FdPureTest::conj_all(out))
    }

    pub(super) fn infer_msg_local_tag_hint(&self, m_local: LocalId, ms: &MsgSetSchema, terms: &[Expr]) -> Option<usize> {
        if ms.variants.len() == 1 {
            return Some(0);
        }
        let tf = ms.tag_field.as_deref()?;
        let mut found: Option<usize> = None;
        for t in terms {
            if let Some(tv) = find_msg_tag_eq_in_expr(t, m_local, tf) {
                let tid = ms.variant_by_tag(Some(&tv))?.tag_id;
                if let Some(prev) = found {
                    if prev != tid {
                        return None;
                    }
                } else {
                    found = Some(tid);
                }
            }
        }
        found
    }

    fn collect_extremum_exprs(&self, e: &Expr, env: &LowerEnv, out: &mut Vec<Expr>) {
        if self.match_extremum_fold(e, env).is_some() {
            if !out.iter().any(|prev| expr_alpha_eq(prev, e)) {
                out.push(e.clone());
            }
            return;
        }
        // Do not hoist extremums inside nested quantifiers that bind new locals.
        match &*e.kind {
            ExprKind::Quant { .. } | ExprKind::SetFilter { .. } | ExprKind::SetMap { .. } | ExprKind::FnConstruct { .. } => {}
            _ => visit::children(e, &mut |c| self.collect_extremum_exprs(c, env, out)),
        }
    }

    fn expr_mentions_hoisted_extremum(&self, e: &Expr, env: &LowerEnv) -> bool {
        if env.find_hoisted_extremum(e).is_some() {
            return true;
        }
        let mut found = false;
        visit::children(e, &mut |c| found |= self.expr_mentions_hoisted_extremum(c, env));
        found
    }

    pub(super) fn expr_only_has_hoisted_extremums(&self, e: &Expr, env: &LowerEnv) -> bool {
        if env.find_hoisted_extremum(e).is_some() {
            return true;
        }
        if matches!(&*e.kind, ExprKind::Choose { .. }) {
            return false;
        }
        let mut ok = true;
        visit::children(e, &mut |c| ok &= self.expr_only_has_hoisted_extremums(c, env));
        ok
    }

    fn match_extremum_fold<'b>(
        &self,
        e: &'b Expr,
        _env: &LowerEnv,
    ) -> Option<(bool, ConstAtom, usize, Option<(LocalId, &'b Expr)>, Arc<str>)> {
        let ExprKind::Builtin { op: B::MapThenFoldSet, args } = &*e.kind else {
            return None;
        };
        if args.len() < 5 {
            return None;
        }
        let is_max = match classify_ac_op(&args[0])? {
            AcOpKind::IntMax => true,
            AcOpKind::IntMin => false,
            _ => return None,
        };
        let base = extract_const_atom(&args[1])?;
        if !matches!(base, ConstAtom::Int(_)) {
            return None;
        }
        if !is_chooses_first_lambda(&args[3]) {
            return None;
        }
        let ExprKind::Lambda { params: f_params, body: f_body } = &*args[2].kind else {
            return None;
        };
        let [f_var] = f_params.as_slice() else { return None };
        let target_set = &args[4];

        // Shape 1: `f = LAMBDA x : x` and `target_set = {m.field : m \in mset}`.
        if matches!(&*f_body.kind, ExprKind::Local(l) if l == f_var) {
            if let ExprKind::SetMap { expr: map_body, bounds } = &*target_set.kind {
                let [Bound { vars: BoundVars::Many(vs), set: mset }] = bounds.as_slice() else {
                    return None;
                };
                let [m_loc] = vs.as_slice() else { return None };
                let ExprKind::Field { record, field } = &*map_body.kind else {
                    return None;
                };
                if !matches!(&*record.kind, ExprKind::Local(l) if l == m_loc) {
                    return None;
                }
                let (ms_id, fl_pred) = self.match_msg_set_or_filter(mset)?;
                return Some((is_max, base, ms_id, fl_pred, field.clone()));
            }
        }
        // Shape 2: `f = LAMBDA m : m.field` and `target_set = mset`.
        if let ExprKind::Field { record, field } = &*f_body.kind {
            if matches!(&*record.kind, ExprKind::Local(l) if l == f_var) {
                let (ms_id, fl_pred) = self.match_msg_set_or_filter(target_set)?;
                return Some((is_max, base, ms_id, fl_pred, field.clone()));
            }
        }
        None
    }

    pub(super) fn match_msg_set_or_filter<'b>(&self, e: &'b Expr) -> Option<(usize, Option<(LocalId, &'b Expr)>)> {
        match &*e.kind {
            ExprKind::SetFilter { bound, pred } => {
                let BoundVars::Many(vs) = &bound.vars else { return None };
                let [fl] = vs.as_slice() else { return None };
                let mv = variable(&bound.set, false)?;
                let ms = self.schema.msg_set_for_var(mv)?;
                Some((ms.msg_id, Some((*fl, pred))))
            }
            _ => {
                let mv = variable(e, false)?;
                let ms = self.schema.msg_set_for_var(mv)?;
                Some((ms.msg_id, None))
            }
        }
    }

    fn lower_extremum_bind(&mut self, e: &Expr, env: &LowerEnv) -> Option<ExtremumBind> {
        let (is_max, base, ms_id, fl_pred, proj_field) = self.match_extremum_fold(e, env)?;
        let base_data_id = self.consts.intern_data(base);
        let ms = &self.schema.msg_sets[ms_id];
        let init_th = (ms.variants.len() == 1).then_some(0);
        let (filter, tag_hint) = if let Some((fl, pred)) = fl_pred {
            let env_m = env.push_msg(fl, ms_id, init_th);
            let (f, env_after) = self.lower_and_with_env(std::slice::from_ref(pred), &env_m)?;
            let th = env_after.msg_index(fl).and_then(|(_, _, th)| th);
            (f, th)
        } else {
            (FdPureTest::Truth(true), init_th)
        };
        let variant = &ms.variants[tag_hint?];
        let proj_coord = variant.fd_data_index(&proj_field)?;
        self.used_choose = true;
        Some(ExtremumBind { is_max, ms: ms_id, base_data_id, filter, proj_coord })
    }

    fn lower_map_update(&mut self, map: &KeyedMapSchema, term: &Expr, env: &LowerEnv) -> Option<Vec<FdMapWrite>> {
        let ExprKind::Builtin { op: B::Eq, args } = &*term.kind else {
            return None;
        };
        let [lhs, rhs] = args.as_slice() else { return None };
        let val_expr = if variable(lhs, true) == Some(map.var) {
            rhs
        } else if variable(rhs, true) == Some(map.var) {
            lhs
        } else {
            return None;
        };
        if variable(val_expr, false) == Some(map.var) {
            return Some(Vec::new());
        }
        let ExprKind::Except { base, updates } = &*val_expr.kind else {
            return None;
        };
        if variable(base, false) != Some(map.var) {
            return None;
        }
        let dim = map.key_masks.len();
        match &map.entry {
            MapEntrySchema::Scalar => {
                let mut writes = Vec::with_capacity(updates.len());
                for (path, value) in updates {
                    if path.len() != dim {
                        return None;
                    }
                    let idxs = extract_except_indices(&path[..dim])?;
                    let key_refs = self.lower_map_index_refs(map, &idxs, env)?;
                    let meta_spec = FdLeafSpec { id: self.intern_atom("scalar-meta".into()), map_reads: vec![] };
                    let kind = if let Some(ca) = extract_const_atom(value) {
                        FdMapWriteKind::ConstVal(self.consts.intern_val(ca), meta_spec)
                    } else {
                        let ve = self.lower_choice_expr(value, env)?;
                        FdMapWriteKind::General(vec![], ve, meta_spec)
                    };
                    writes.push(FdMapWrite { map_id: map.map_id, key_refs, kind });
                }
                Some(writes)
            }
            MapEntrySchema::Record { tracked_data_fields, tracked_val_field, .. } => {
                // Group consecutive field updates targeting the exact same slot `key_refs`.
                let mut grouped: Vec<(Vec<FdKeyRef>, BTreeMap<Arc<str>, &Expr>)> = Vec::new();
                for (path, value) in updates {
                    if path.len() != dim + 1 {
                        return None;
                    }
                    let idxs = extract_except_indices(&path[..dim])?;
                    let key_refs = self.lower_map_index_refs(map, &idxs, env)?;
                    let ExceptKey::Field(fname) = &path[dim] else {
                        return None;
                    };
                    if let Some(last) = grouped.last_mut().filter(|(k, _)| *k == key_refs) {
                        let std::collections::btree_map::Entry::Vacant(slot) = last.1.entry(fname.clone()) else {
                            return None;
                        };
                        slot.insert(value);
                    } else {
                        let mut fm = BTreeMap::new();
                        fm.insert(fname.clone(), value);
                        grouped.push((key_refs, fm));
                    }
                }
                let mut writes = Vec::with_capacity(grouped.len());
                for (key_refs, field_map) in grouped {
                    // Validate all non-tracked field updates are key-free leaves.
                    let mut meta_reads = Vec::new();
                    for (fname, &fexpr) in &field_map {
                        if !tracked_data_fields.contains(fname) && tracked_val_field.as_ref() != Some(fname) {
                            self.validate_leaf_expr(fexpr, env, &mut meta_reads)?;
                        }
                    }
                    let meta_spec = FdLeafSpec { id: self.intern_atom(format!("rec-meta:{field_map:?}")), map_reads: meta_reads };

                    let touches_tracked = tracked_data_fields.iter().any(|f| field_map.contains_key(f))
                        || tracked_val_field.as_ref().is_some_and(|f| field_map.contains_key(f));
                    if !touches_tracked {
                        writes.push(FdMapWrite { map_id: map.map_id, key_refs, kind: FdMapWriteKind::KeepTracked(meta_spec) });
                        continue;
                    }
                    // Check if all tracked data + val fields are copied directly from ONE bound message `m`.
                    if let Some(mi) = self.match_copy_from_msg(tracked_data_fields, tracked_val_field, &field_map, env) {
                        writes.push(FdMapWrite { map_id: map.map_id, key_refs, kind: FdMapWriteKind::CopyFromMsg(mi, meta_spec) });
                        continue;
                    }
                    // General slot write.
                    let mut drs = Vec::with_capacity(tracked_data_fields.len());
                    for (ci, df) in tracked_data_fields.iter().enumerate() {
                        if let Some(&fe) = field_map.get(df) {
                            drs.push(self.lower_data_ref(fe, env)?);
                        } else {
                            drs.push(FdDataRef::MapTrackedData(map.map_id, key_refs.clone(), ci));
                        }
                    }
                    let ve = if let Some(vf) = tracked_val_field {
                        if let Some(&fe) = field_map.get(vf) {
                            self.lower_choice_expr(fe, env)?
                        } else {
                            let spec = FdLeafSpec {
                                id: self.intern_atom(format!("keep-val:{}:{vf}", map.map_id)),
                                map_reads: vec![(map.map_id, key_refs.clone())],
                            };
                            FdChoiceExpr::Pure(spec)
                        }
                    } else {
                        FdChoiceExpr::ConstVal(self.consts.intern_val(ConstAtom::Int(0)))
                    };
                    writes.push(FdMapWrite { map_id: map.map_id, key_refs, kind: FdMapWriteKind::General(drs, ve, meta_spec) });
                }
                Some(writes)
            }
        }
    }

    fn match_copy_from_msg(
        &self,
        tracked_data_fields: &[Arc<str>],
        tracked_val_field: &Option<Arc<str>>,
        field_map: &BTreeMap<Arc<str>, &Expr>,
        env: &LowerEnv,
    ) -> Option<usize> {
        let vf = tracked_val_field.as_ref()?;
        let val_e = *field_map.get(vf)?;
        let ExprKind::Field { record, field: src_vf } = &*val_e.kind else {
            return None;
        };
        let ExprKind::Local(ml) = &*record.kind else { return None };
        let (mi, ms_id, tag_hint) = env.msg_index(*ml)?;
        let ms = &self.schema.msg_sets[ms_id];
        let variant = &ms.variants[tag_hint?];
        if !variant.is_val_field(src_vf) || variant.fd_data_fields.len() != tracked_data_fields.len() {
            return None;
        }
        for (ci, df) in tracked_data_fields.iter().enumerate() {
            let de = *field_map.get(df)?;
            let ExprKind::Field { record: r2, field: src_df } = &*de.kind else {
                return None;
            };
            if !matches!(&*r2.kind, ExprKind::Local(l2) if l2 == ml) {
                return None;
            }
            if variant.fd_data_fields[ci] != *src_df {
                return None;
            }
        }
        Some(mi)
    }

    fn lower_msg_insert(&mut self, ms: &MsgSetSchema, rec: &Expr, env: &LowerEnv) -> Option<FdMsgStep> {
        let ExprKind::Record(fields) = &*rec.kind else {
            return None;
        };
        let variant = ms.variant_for_record(fields)?;

        let mut sym_keys = Vec::with_capacity(variant.fd_sym_fields.len());
        for (sf, expected_mask) in &variant.fd_sym_fields {
            let (_, fe) = fields.iter().find(|(k, _)| k == sf)?;
            let (kr, m) = self.lower_key_ref(fe, env)?;
            if m != *expected_mask {
                return None;
            }
            sym_keys.push(kr);
        }
        let mut extra_keys = Vec::with_capacity(variant.extra_sym_fields.len());
        for (sf, expected_mask) in &variant.extra_sym_fields {
            let (_, fe) = fields.iter().find(|(k, _)| k == sf)?;
            let (kr, m) = self.lower_key_ref(fe, env)?;
            if m != *expected_mask {
                return None;
            }
            extra_keys.push(kr);
        }
        let mut meta_reads = Vec::new();
        for mf in &variant.meta_fields {
            let (_, fe) = fields.iter().find(|(k, _)| k == mf)?;
            self.validate_leaf_expr(fe, env, &mut meta_reads)?;
        }
        let meta_spec = FdLeafSpec { id: self.intern_atom(format!("msg-meta:{}", variant.tag_id)), map_reads: meta_reads };

        // Check `FromMapSlot` first (e.g. `Phase1b` reading `aState[m.ins][acc].{bal, val}`).
        if let Some((map_id, krs)) = self.match_msg_from_map_slot(variant, fields, env) {
            return Some(FdMsgStep::Insert {
                tag: variant.tag_id,
                fd_key: FdKeySpec { sym_keys, data_keys: Vec::new() },
                extra_keys,
                meta_spec,
                val_src: Box::new(FdMsgValSource::FromMapSlot(map_id, krs)),
            });
        }
        // Check `FromMsg` next (copying `fdKey` + `val` from a bound message `m`).
        if let Some(mi) = self.match_msg_from_msg(variant, fields, &sym_keys, env) {
            return Some(FdMsgStep::Insert {
                tag: variant.tag_id,
                fd_key: FdKeySpec { sym_keys, data_keys: Vec::new() },
                extra_keys,
                meta_spec,
                val_src: Box::new(FdMsgValSource::FromMsg(mi)),
            });
        }
        // Otherwise `Expr`.
        let mut data_keys = Vec::with_capacity(variant.fd_data_fields.len());
        for df in &variant.fd_data_fields {
            let (_, fe) = fields.iter().find(|(k, _)| k == df)?;
            data_keys.push(self.lower_data_ref(fe, env)?);
        }
        let val_expr = if let Some(vf) = &variant.val_field {
            let (_, fe) = fields.iter().find(|(k, _)| k == vf)?;
            self.lower_choice_expr(fe, env)?
        } else {
            FdChoiceExpr::ConstVal(self.consts.intern_val(ConstAtom::Int(0)))
        };
        Some(FdMsgStep::Insert {
            tag: variant.tag_id,
            fd_key: FdKeySpec { sym_keys, data_keys },
            extra_keys,
            meta_spec,
            val_src: Box::new(FdMsgValSource::Expr(val_expr)),
        })
    }

    fn match_msg_from_map_slot(
        &self,
        variant: &MsgVariantSchema,
        fields: &[(Arc<str>, Expr)],
        env: &LowerEnv,
    ) -> Option<(usize, Vec<FdKeyRef>)> {
        let vf = variant.val_field.as_ref()?;
        let (_, val_e) = fields.iter().find(|(k, _)| k == vf)?;
        let ExprKind::Field { record: map_app, field: map_vf } = &*val_e.kind else {
            return None;
        };
        let (mv, idxs) = match_chained_var_app(map_app)?;
        let map = self.schema.map_for_var(mv)?;
        let MapEntrySchema::Record { tracked_data_fields, tracked_val_field, .. } = &map.entry else {
            return None;
        };
        if tracked_val_field.as_ref() != Some(map_vf) || tracked_data_fields.len() != variant.fd_data_fields.len() {
            return None;
        }
        let krs = self.lower_map_index_refs(map, &idxs, env)?;
        for (ci, df) in variant.fd_data_fields.iter().enumerate() {
            let (_, de) = fields.iter().find(|(k, _)| k == df)?;
            let ExprKind::Field { record: app2, field: map_df } = &*de.kind else {
                return None;
            };
            let (mv2, idxs2) = match_chained_var_app(app2)?;
            if mv2 != mv || tracked_data_fields[ci] != *map_df {
                return None;
            }
            let krs2 = self.lower_map_index_refs(map, &idxs2, env)?;
            if krs2 != krs {
                return None;
            }
        }
        Some((map.map_id, krs))
    }

    fn match_msg_from_msg(
        &self,
        variant: &MsgVariantSchema,
        fields: &[(Arc<str>, Expr)],
        sym_keys: &[FdKeyRef],
        env: &LowerEnv,
    ) -> Option<usize> {
        let vf = variant.val_field.as_ref()?;
        let (_, val_e) = fields.iter().find(|(k, _)| k == vf)?;
        let ExprKind::Field { record, field: src_vf } = &*val_e.kind else {
            return None;
        };
        let ExprKind::Local(ml) = &*record.kind else { return None };
        let (mi, ms_id, tag_hint) = env.msg_index(*ml)?;
        let src_v = &self.schema.msg_sets[ms_id].variants[tag_hint?];
        if !src_v.is_val_field(src_vf)
            || src_v.fd_sym_fields.len() != sym_keys.len()
            || src_v.fd_data_fields.len() != variant.fd_data_fields.len()
        {
            return None;
        }
        for (idx, kr) in sym_keys.iter().enumerate() {
            if *kr != FdKeyRef::MsgFdKey(mi, idx) {
                return None;
            }
        }
        for (ci, df) in variant.fd_data_fields.iter().enumerate() {
            let (_, de) = fields.iter().find(|(k, _)| k == df)?;
            let ExprKind::Field { record: r2, field: src_df } = &*de.kind else {
                return None;
            };
            if !matches!(&*r2.kind, ExprKind::Local(l2) if l2 == ml) || src_v.fd_data_fields[ci] != *src_df {
                return None;
            }
        }
        Some(mi)
    }
}
