//! State-variable shape classification, k-subset family matching, and choice-aware
//! branch splitting for `choose_sym`.

pub(super) use super::super::hir_util::mentions_primed_var;
pub(super) use super::super::sym_groups::{comparable, group_mask_exact, independent, mask_atoms_domain, validate_typed_groups, GroupInfo};
use super::super::{
    branches_with_hooks,
    domain::{self, Atom, Domain},
    max_local, variable, Branch, BranchSplitHooks, ExistsHandling,
};
use super::GroupMask;
use crate::{builtins::Builtin as B, hir::*, visit, Program};
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;
use tlx_front::cfg::{CfgValue, Config};

#[derive(Clone, Debug)]
pub(super) enum VarShape {
    Core,
    FixedMap { mask: GroupMask, map_id: usize },
    ScalarSlot { mask: GroupMask, has_fixed: bool, slot_id: usize },
    KeySetFlag { mask: GroupMask, flag_id: usize },
    BoolMapFlag { mask: GroupMask, flag_id: usize },
    MsgSet { mask: GroupMask, msg_id: usize, fields: Vec<Arc<str>>, key_field: Arc<str>, val_field: Option<Arc<str>> },
}

#[allow(clippy::too_many_arguments)] // per-shape counters and group mask accumulate across variables in one pass
pub(super) fn classify_var(
    groups: &[GroupInfo],
    all_keys: &BTreeSet<Atom>,
    d: &Domain,
    proj_fields: Option<&BTreeSet<Arc<str>>>,
    num_maps: &mut usize,
    num_slots: &mut usize,
    num_flags: &mut usize,
    num_msgs: &mut usize,
    used_groups: &mut GroupMask,
) -> Option<VarShape> {
    if independent(d, all_keys) {
        return Some(VarShape::Core);
    }
    match d {
        Domain::Function(ks, payload) if independent(payload, all_keys) && comparable(payload) && domain::compatible(ks) => {
            let (mask, fixed) = group_mask_exact(groups, ks)?;
            if mask == 0 || !fixed.is_empty() {
                return None;
            }
            *used_groups |= mask;
            if is_pure_bool_domain(payload) {
                let flag_id = *num_flags;
                *num_flags += 1;
                Some(VarShape::BoolMapFlag { mask, flag_id })
            } else {
                let map_id = *num_maps;
                *num_maps += 1;
                Some(VarShape::FixedMap { mask, map_id })
            }
        }
        Domain::Atoms(atoms) if domain::compatible(atoms) => {
            let (mask, fixed) = group_mask_exact(groups, atoms)?;
            if mask == 0 {
                return None;
            }
            let slot_id = *num_slots;
            *num_slots += 1;
            *used_groups |= mask;
            Some(VarShape::ScalarSlot { mask, has_fixed: !fixed.is_empty(), slot_id })
        }
        Domain::Set(elem) => {
            if let Domain::Atoms(atoms) = &**elem {
                if !domain::compatible(atoms) {
                    return None;
                }
                let (mask, fixed) = group_mask_exact(groups, atoms)?;
                if mask == 0 || !fixed.is_empty() {
                    return None;
                }
                let flag_id = *num_flags;
                *num_flags += 1;
                *used_groups |= mask;
                return Some(VarShape::KeySetFlag { mask, flag_id });
            }
            if let Domain::Record(fs) = &**elem {
                if !comparable(elem) || fs.keys().any(|name| all_keys.contains(&Atom::Str(name.clone()))) {
                    return None;
                }
                let dep: Vec<(&Arc<str>, &Domain)> = fs.iter().filter(|(_, fd)| !independent(fd, all_keys)).collect();
                let [(kf, Domain::Atoms(atoms))] = dep.as_slice() else { return None };
                if !domain::compatible(atoms) {
                    return None;
                }
                let (mask, fixed) = group_mask_exact(groups, atoms)?;
                if mask == 0 || !fixed.is_empty() {
                    return None;
                }
                let val_field = match proj_fields {
                    None => None,
                    Some(pfs) if pfs.is_empty() => None,
                    Some(pfs) if pfs.len() == 1 => {
                        let vf = pfs.iter().next()?.clone();
                        if &vf == *kf || !fs.contains_key(&vf) {
                            return None;
                        }
                        Some(vf)
                    }
                    Some(_) => return None,
                };
                let msg_id = *num_msgs;
                *num_msgs += 1;
                *used_groups |= mask;
                return Some(VarShape::MsgSet { mask, msg_id, fields: fs.keys().cloned().collect(), key_field: (*kf).clone(), val_field });
            }
            None
        }
        _ => None,
    }
}

pub(super) fn is_pure_bool_domain(d: &Domain) -> bool {
    matches!(d, Domain::Atoms(bs) if !bs.is_empty() && bs.iter().all(|a| matches!(a, Atom::Bool(_))))
}

pub(super) fn domain_is_integer(d: &Domain) -> bool {
    match d {
        Domain::Integer(_) => true,
        Domain::Atoms(as_) if !as_.is_empty() => as_.iter().all(|a| matches!(a, Atom::Num(_))),
        _ => false,
    }
}

/// Check if `set_expr` is a 0-ary `CONSTANT` bound in `cfg` to the exact set of all
/// `k`-element subsets of one symmetry group (`1 <= k <= n`, `|S| == C(n, k)`),
/// such as `Offers = {{matches, paper}, {matches, tobacco}, {paper, tobacco}}`.
pub(super) fn exact_k_subset_family(program: &Program, cfg: &Config, set_expr: &Expr, groups: &[GroupInfo]) -> Option<(GroupMask, usize)> {
    let ExprKind::Const(cid) = &*set_expr.kind else { return None };
    let cname = &program.consts[cid.idx()].name;
    let cval = cfg.last_constant_value(cname)?;
    let CfgValue::Set(subsets) = cval else { return None };
    if subsets.is_empty() {
        return None;
    }
    let mut parsed_subsets: BTreeSet<BTreeSet<Atom>> = BTreeSet::new();
    let mut card_opt: Option<usize> = None;
    for item in subsets {
        let CfgValue::Set(elems) = item else { return None };
        let mut s = BTreeSet::new();
        for el in elems {
            let atom = match el {
                CfgValue::ModelValue(mv) => Atom::Model(mv.as_str().into()),
                CfgValue::Str(sv) => Atom::Str(sv.as_str().into()),
                _ => return None,
            };
            s.insert(atom);
        }
        if s.len() != elems.len() || s.is_empty() {
            return None;
        }
        match card_opt {
            None => card_opt = Some(s.len()),
            Some(k) if k != s.len() => return None,
            Some(_) => {}
        }
        parsed_subsets.insert(s);
    }
    let k = card_opt?;
    for (gi, g) in groups.iter().enumerate() {
        if k <= g.size && parsed_subsets.iter().all(|s| s.is_subset(&g.keys)) {
            if parsed_subsets.len() == binomial(g.size, k) {
                return Some((1u16 << gi, k));
            }
            return None;
        }
    }
    None
}

fn binomial(n: usize, k: usize) -> usize {
    if k > n {
        return 0;
    }
    let mut res = 1usize;
    for i in 0..k {
        res = res * (n - i) / (i + 1);
    }
    res
}

pub(in crate::optimize::phase) fn expr_has_choose(e: &Expr) -> bool {
    if matches!(&*e.kind, ExprKind::Choose { .. }) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |c| found |= expr_has_choose(c));
    found
}

pub(super) fn collect_primed_vars(e: &Expr, in_prime: bool, out: &mut BTreeSet<VarId>) {
    match &*e.kind {
        ExprKind::Var(v) if in_prime => {
            out.insert(*v);
        }
        ExprKind::Builtin { op: B::Prime | B::Unchanged, args } => {
            for a in args {
                collect_primed_vars(a, true, out);
            }
        }
        _ => visit::children(e, &mut |c| collect_primed_vars(c, in_prime, out)),
    }
}

pub(super) fn collect_projected_fields(e: &Expr, fold_vars: &HashMap<LocalId, Option<Expr>>, out: &mut HashMap<VarId, BTreeSet<Arc<str>>>) {
    if let ExprKind::Field { record, field } = &*e.kind {
        if let ExprKind::Choose { vars: BoundVars::Many(ids), set: Some(cset), .. } = &*record.kind {
            if let [v] = ids.as_slice() {
                if !fold_vars.contains_key(v) {
                    let mv_opt = match &*cset.kind {
                        ExprKind::SetFilter { bound, .. } => variable(&bound.set, false),
                        _ => variable(cset, false),
                    };
                    if let Some(mv) = mv_opt {
                        out.entry(mv).or_default().insert(field.clone());
                    }
                }
            }
        }
    }
    visit::children(e, &mut |c| collect_projected_fields(c, fold_vars, out));
}

struct ChooseSplitHooks;

impl BranchSplitHooks for ChooseSplitHooks {
    fn split_if(&self) -> bool {
        true
    }

    fn on_exists(&self, bounds: &[Bound], _body: &Expr) -> ExistsHandling {
        if bounds.iter().any(|b| expr_has_choose(&b.set)) {
            ExistsHandling::Reject
        } else {
            ExistsHandling::Hoist
        }
    }

    fn allow_empty_and_factor(&self, prior: &Branch) -> bool {
        !prior.terms.iter().any(expr_has_choose)
    }

    fn allow_and_join(&self, prior: &Branch, next: &Branch) -> bool {
        !prior.terms.iter().any(expr_has_choose) || next.bounds.is_empty()
    }

    fn allow_if_split(&self, cond: &Expr, then_empty: bool, els_empty: bool, then_has_bounds: bool, els_has_bounds: bool) -> bool {
        !(expr_has_choose(cond) && (then_empty || els_empty || then_has_bounds || els_has_bounds))
    }
}

pub(super) fn split_branches(e: &Expr) -> Option<Vec<Branch>> {
    branches_with_hooks(e, &ChooseSplitHooks)
}

pub(super) fn max_local_in_branches(bs: &[Branch]) -> u32 {
    let mut m = 0;
    for b in bs {
        for bnd in &b.bounds {
            for id in bnd.vars.locals() {
                m = m.max(id.0);
            }
            m = m.max(max_local(&bnd.set));
        }
        for t in &b.terms {
            m = m.max(max_local(t));
        }
    }
    m
}
