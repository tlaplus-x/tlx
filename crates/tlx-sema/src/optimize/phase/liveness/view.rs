//! Dead-slot sentinel synthesis and projected `VIEW` HIR construction for
//! phase-dependent field masking.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, visit, Program};

use super::super::domain::{Atom, Domain, Domains};
use super::super::{binding, mentions_local, Branch};
use super::{is_singleton_domain, unwrap_init_map_body, Analysis, Control, Slot};

fn is_closed_const_expr(domains: &Domains, e: &Expr, depth: usize) -> bool {
    if depth >= 16 {
        return false;
    }
    if domains.atom_value(e).is_some() {
        return true;
    }
    match &*e.kind {
        ExprKind::Const(_) => true,
        ExprKind::SetEnum(es) | ExprKind::Tuple(es) => es.iter().all(|x| is_closed_const_expr(domains, x, depth + 1)),
        ExprKind::Record(fs) => fs.iter().all(|(_, x)| is_closed_const_expr(domains, x, depth + 1)),
        ExprKind::FnConstruct { bounds, body } if bounds.len() == 1 => {
            let b = &bounds[0];
            if let BoundVars::Many(ids) = &b.vars {
                ids.len() == 1
                    && domains.exact_set(&b.set).is_some()
                    && !mentions_local(body, ids[0])
                    && is_closed_const_expr(domains, body, depth + 1)
            } else {
                false
            }
        }
        _ => false,
    }
}

impl Analysis<'_> {
    fn init_seed_for_slot(&self, slot: &Slot, initial: &[Branch]) -> Option<Expr> {
        let first = initial.first()?;
        match (&self.control, slot) {
            (Control::RecordField { var, .. }, Slot::RecordField(field)) => {
                let rhs = binding(first, *var, false)?;
                let rec = match self.keys {
                    None => &rhs,
                    Some(ks) => unwrap_init_map_body(self.domains, &rhs, ks)?.0,
                };
                let ExprKind::Record(fs) = &*rec.kind else { return None };
                let (_, val) = fs.iter().find(|(f, _)| f == field)?;
                is_closed_const_expr(self.domains, val, 0).then(|| val.clone())
            }
            (Control::Var { .. }, Slot::CompanionVar(v)) => {
                let rhs = binding(first, *v, false)?;
                let body = match self.keys {
                    None => &rhs,
                    Some(ks) => {
                        let (body, k_id) = unwrap_init_map_body(self.domains, &rhs, ks)?;
                        if mentions_local(body, k_id) {
                            return None;
                        }
                        body
                    }
                };
                is_closed_const_expr(self.domains, body, 0).then(|| body.clone())
            }
            _ => None,
        }
    }

    fn is_avoided_atom(a: &Atom, avoid_keys: Option<&BTreeSet<Arc<str>>>, avoid_ints: Option<&BTreeSet<i32>>) -> bool {
        match a {
            Atom::Model(m) | Atom::Str(m) => avoid_keys.is_some_and(|s| s.contains(m)),
            Atom::Num(n) => i32::try_from(*n).ok().is_some_and(|k| avoid_ints.is_some_and(|s| s.contains(&k))),
            Atom::Bool(_) => false,
        }
    }

    fn expr_mentions_avoided_key(&self, e: &Expr, avoid_keys: Option<&BTreeSet<Arc<str>>>, avoid_ints: Option<&BTreeSet<i32>>) -> bool {
        let has_names = avoid_keys.is_some_and(|s| !s.is_empty());
        let has_ints = avoid_ints.is_some_and(|s| !s.is_empty());
        if !has_names && !has_ints {
            return false;
        }
        let avoid = avoid_keys.filter(|s| !s.is_empty());
        match &*e.kind {
            ExprKind::Const(_) => {
                if let Some(a) = self.domains.atom_value(e) {
                    return Self::is_avoided_atom(&a, avoid, avoid_ints);
                }
                if let Some(set) = self.domains.exact_set(e) {
                    return set.iter().any(|a| Self::is_avoided_atom(a, avoid, avoid_ints));
                }
                true
            }
            ExprKind::Field { field, .. } if avoid.is_some_and(|s| s.contains(field)) => true,
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) if fs.iter().any(|(k, _)| avoid.is_some_and(|s| s.contains(k))) => true,
            ExprKind::Except { updates, .. }
                if updates
                    .iter()
                    .any(|(p, _)| p.iter().any(|seg| matches!(seg, ExceptKey::Field(f) if avoid.is_some_and(|s| s.contains(f))))) =>
            {
                true
            }
            _ => {
                if let Some(a) = self.domains.atom_value(e) {
                    if Self::is_avoided_atom(&a, avoid, avoid_ints) {
                        return true;
                    }
                }
                let mut found = false;
                visit::children(e, &mut |c| found |= self.expr_mentions_avoided_key(c, avoid, avoid_ints));
                found
            }
        }
    }

    pub(in crate::optimize::phase::liveness) fn sentinel_for_slot(
        &self,
        slot: &Slot,
        initial: &[Branch],
        avoid_keys: Option<&BTreeSet<Arc<str>>>,
        avoid_ints: Option<&BTreeSet<i32>>,
        span: Span,
    ) -> Option<Expr> {
        let dom = self.slot_domain(slot)?;
        let init_seed = self.init_seed_for_slot(slot, initial);
        Some(self.sentinel_expr(dom, init_seed.as_ref(), avoid_keys, avoid_ints, span))
    }

    fn sentinel_expr(
        &self,
        dom: &Domain,
        init_seed: Option<&Expr>,
        avoid_keys: Option<&BTreeSet<Arc<str>>>,
        avoid_ints: Option<&BTreeSet<i32>>,
        span: Span,
    ) -> Expr {
        match dom {
            Domain::Atoms(atoms) if !atoms.is_empty() => {
                if let Some(seed) = init_seed {
                    if let Some(a) = self.domains.atom_value(seed) {
                        if atoms.contains(&a) && !Self::is_avoided_atom(&a, avoid_keys, avoid_ints) {
                            if let Some(e) = self.domains.atom_expr(&a, span) {
                                return e;
                            }
                        }
                    }
                }
                for preferred in [Atom::Num(0), Atom::Bool(false), Atom::Str("".into())] {
                    if atoms.contains(&preferred) && !Self::is_avoided_atom(&preferred, avoid_keys, avoid_ints) {
                        if let Some(e) = self.domains.atom_expr(&preferred, span) {
                            return e;
                        }
                    }
                }
                for a in atoms {
                    if !Self::is_avoided_atom(a, avoid_keys, avoid_ints) {
                        if let Some(e) = self.domains.atom_expr(a, span) {
                            return e;
                        }
                    }
                }
            }
            Domain::Integer(lo) => {
                let base = if *lo <= 0 { 0i128 } else { *lo };
                if let Ok(base_i32) = i32::try_from(base) {
                    if !avoid_ints.is_some_and(|s| s.contains(&base_i32)) {
                        return Expr::new(ExprKind::Num(base), span);
                    }
                    // Pick the smallest non-avoided integer at or below/above `base`.
                    for cand in [-1i32, 0, 1, -2, 2] {
                        if !avoid_ints.is_some_and(|s| s.contains(&cand)) {
                            return Expr::new(ExprKind::Num(i128::from(cand)), span);
                        }
                    }
                }
            }
            Domain::Set(_) => return Expr::new(ExprKind::SetEnum(vec![]), span),
            Domain::Seq(_) => return Expr::new(ExprKind::Tuple(vec![]), span),
            Domain::Record(fs) if !fs.keys().any(|k| avoid_keys.is_some_and(|s| s.contains(k))) => {
                let mut init_fields: BTreeMap<&str, &Expr> = BTreeMap::new();
                if let Some(seed) = init_seed {
                    if let ExprKind::Record(sfs) = &*seed.kind {
                        for (k, v) in sfs {
                            init_fields.insert(k.as_ref(), v);
                        }
                    }
                }
                let built: Vec<(Arc<str>, Expr)> = fs
                    .iter()
                    .map(|(k, d)| (k.clone(), self.sentinel_expr(d, init_fields.get(k.as_ref()).copied(), avoid_keys, avoid_ints, span)))
                    .collect();
                return Expr::new(ExprKind::Record(built), span);
            }
            _ => {}
        }
        if let Some(seed) = init_seed {
            if !self.expr_mentions_avoided_key(seed, avoid_keys, avoid_ints) {
                return seed.clone();
            }
        }
        Expr::new(ExprKind::Bool(false), span)
    }

    fn masked_value_expr(&self, ctrl_expr: Expr, val_expr: Expr, live: &BTreeSet<Atom>, sentinel: Expr, span: Span) -> Option<Expr> {
        let dead: Vec<Expr> = self.phases.difference(live).map(|p| self.domains.atom_expr(p, span)).collect::<Option<_>>()?;
        if dead.is_empty() {
            return None;
        }
        if live.is_empty() {
            return Some(sentinel);
        }
        let live_exprs: Vec<Expr> = live.iter().map(|p| self.domains.atom_expr(p, span)).collect::<Option<_>>()?;
        // Branch on the smaller of `live` vs `dead`, using scalar `=` for a singleton.
        if live_exprs.len() <= dead.len() {
            let cond = if live_exprs.len() == 1 {
                Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![ctrl_expr, live_exprs.into_iter().next().unwrap()] }, span)
            } else {
                Expr::new(ExprKind::Builtin { op: B::In, args: vec![ctrl_expr, Expr::new(ExprKind::SetEnum(live_exprs), span)] }, span)
            };
            Some(Expr::new(ExprKind::If { cond, then: val_expr, els: sentinel }, span))
        } else {
            let cond = if dead.len() == 1 {
                Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![ctrl_expr, dead.into_iter().next().unwrap()] }, span)
            } else {
                Expr::new(ExprKind::Builtin { op: B::In, args: vec![ctrl_expr, Expr::new(ExprKind::SetEnum(dead), span)] }, span)
            };
            Some(Expr::new(ExprKind::If { cond, then: sentinel, els: val_expr }, span))
        }
    }

    /// Return the map `{var -> masked_expr}` for every state variable masked by
    /// this phase-liveness analysis, plus the human-readable masked field names.
    /// Shared by standalone `PhaseField` and sequential multi-stage composition.
    pub(in crate::optimize::phase) fn view_masked_vars(
        &self,
        program: &Program,
        initial: &[Branch],
        avoid_keys: Option<&BTreeSet<Arc<str>>>,
        avoid_ints: Option<&BTreeSet<i32>>,
    ) -> Option<(BTreeMap<VarId, Expr>, Vec<String>)> {
        match &self.control {
            Control::RecordField { var, field: ctrl_field } => {
                self.masked_record_field(program, *var, ctrl_field, initial, avoid_keys, avoid_ints)
            }
            Control::Var { var: ctrl } => self.masked_companion_vars(program, *ctrl, initial, avoid_keys, avoid_ints),
        }
    }

    pub(in crate::optimize::phase::liveness) fn view(
        &self,
        program: &Program,
        initial: &[Branch],
        avoid_keys: Option<&BTreeSet<Arc<str>>>,
        avoid_ints: Option<&BTreeSet<i32>>,
    ) -> Option<(Expr, Vec<String>)> {
        let (masked, fields) = self.view_masked_vars(program, initial, avoid_keys, avoid_ints)?;
        let span = program.vars[self.control.var().idx()].span;
        let values = program
            .vars
            .iter()
            .enumerate()
            .map(|(i, v)| {
                let vid = VarId(i as u32);
                masked.get(&vid).cloned().unwrap_or_else(|| Expr::new(ExprKind::Var(vid), v.span))
            })
            .collect();
        Some((Expr::new(ExprKind::Tuple(values), span), fields))
    }

    fn masked_record_field(
        &self,
        program: &Program,
        var: VarId,
        ctrl_field: &Arc<str>,
        initial: &[Branch],
        avoid_keys: Option<&BTreeSet<Arc<str>>>,
        avoid_ints: Option<&BTreeSet<i32>>,
    ) -> Option<(BTreeMap<VarId, Expr>, Vec<String>)> {
        let span = program.vars[var.idx()].span;
        let var_expr = Expr::new(ExprKind::Var(var), span);
        let local = LocalId(program.locals.len() as u32);
        let record = if self.keys.is_some() {
            Expr::new(ExprKind::FnApp { func: var_expr.clone(), args: vec![Expr::new(ExprKind::Local(local), span)] }, span)
        } else {
            var_expr.clone()
        };
        let mut updates = Vec::new();
        let mut fields = Vec::new();
        for (slot, live) in &self.live {
            let Slot::RecordField(field) = slot else { continue };
            if field == ctrl_field || live.len() >= self.phases.len() {
                continue;
            }
            let dom = self.slot_domain(slot)?;
            if is_singleton_domain(dom) {
                continue;
            }
            let init_seed = self.init_seed_for_slot(slot, initial);
            let sentinel = self.sentinel_expr(dom, init_seed.as_ref(), avoid_keys, avoid_ints, span);
            let ctrl_expr = Expr::new(ExprKind::Field { record: record.clone(), field: ctrl_field.clone() }, span);
            let old = Expr::new(ExprKind::Field { record: record.clone(), field: field.clone() }, span);
            let value = self.masked_value_expr(ctrl_expr, old, live, sentinel, span)?;
            updates.push((vec![ExceptKey::Field(field.clone())], value));
            fields.push(format!("{}{}.{field}", program.vars[var.idx()].name, if self.keys.is_some() { "[*]" } else { "" }));
        }
        if updates.is_empty() {
            return None;
        }
        let mut projected = Expr::new(ExprKind::Except { base: record, updates }, span);
        if self.keys.is_some() {
            let set = Expr::new(ExprKind::Builtin { op: B::Domain, args: vec![var_expr] }, span);
            projected =
                Expr::new(ExprKind::FnConstruct { bounds: vec![Bound { vars: BoundVars::Many(vec![local]), set }], body: projected }, span);
        }
        Some((BTreeMap::from([(var, projected)]), fields))
    }

    fn masked_companion_vars(
        &self,
        program: &Program,
        ctrl: VarId,
        initial: &[Branch],
        avoid_keys: Option<&BTreeSet<Arc<str>>>,
        avoid_ints: Option<&BTreeSet<i32>>,
    ) -> Option<(BTreeMap<VarId, Expr>, Vec<String>)> {
        let mut next_local = program.locals.len() as u32;
        let ctrl_span = program.vars[ctrl.idx()].span;
        let ctrl_var_expr = Expr::new(ExprKind::Var(ctrl), ctrl_span);
        let mut projected_vars: BTreeMap<VarId, Expr> = BTreeMap::new();
        let mut fields = Vec::new();
        for (slot, live) in &self.live {
            let Slot::CompanionVar(v) = *slot else { continue };
            if live.len() >= self.phases.len() {
                continue;
            }
            let dom = self.slot_domain(slot)?;
            if is_singleton_domain(dom) {
                continue;
            }
            let v_span = program.vars[v.idx()].span;
            let v_expr = Expr::new(ExprKind::Var(v), v_span);
            let init_seed = self.init_seed_for_slot(slot, initial);
            let sentinel = self.sentinel_expr(dom, init_seed.as_ref(), avoid_keys, avoid_ints, v_span);
            let projected = if self.keys.is_some() {
                let local = LocalId(next_local);
                next_local += 1;
                let key_expr = Expr::new(ExprKind::Local(local), v_span);
                let ctrl_at_k = Expr::new(ExprKind::FnApp { func: ctrl_var_expr.clone(), args: vec![key_expr.clone()] }, v_span);
                let val_at_k = Expr::new(ExprKind::FnApp { func: v_expr.clone(), args: vec![key_expr] }, v_span);
                let body = self.masked_value_expr(ctrl_at_k, val_at_k, live, sentinel, v_span)?;
                let set = Expr::new(ExprKind::Builtin { op: B::Domain, args: vec![v_expr] }, v_span);
                Expr::new(ExprKind::FnConstruct { bounds: vec![Bound { vars: BoundVars::Many(vec![local]), set }], body }, v_span)
            } else {
                self.masked_value_expr(ctrl_var_expr.clone(), v_expr, live, sentinel, v_span)?
            };
            projected_vars.insert(v, projected);
            fields.push(format!("{}{}", program.vars[v.idx()].name, if self.keys.is_some() { "[*]" } else { "" }));
        }
        if projected_vars.is_empty() {
            return None;
        }
        Some((projected_vars, fields))
    }
}
