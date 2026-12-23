//! State-variable shape classification, symmetry-group validation, key reference IR,
//! k-subset family matching, and choice-aware branch splitting for `choose_sym`.

pub(super) use super::super::hir_util::mentions_primed_var;
use super::super::{
    branches_with_hooks,
    domain::{self, Atom, Domain},
    expr_has_choose, variable, Branch, BranchSplitHooks, ExistsHandling, SymGroup, SymGroupKind,
};
use crate::{hir::*, visit, Program};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;
use tlx_front::cfg::{CfgValue, Config};

pub(super) type GroupMask = u16;

#[derive(Clone, Debug)]
pub(super) struct GroupInfo {
    pub(super) keys: BTreeSet<Atom>,
    pub(super) size: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum KeyRef {
    Bound(usize),
    Slot(usize),
    Fixed(usize),
}

impl KeyRef {
    pub(super) fn lean(self) -> String {
        match self {
            Self::Bound(i) => format!("(KeyRef.bound {i})"),
            Self::Slot(s) => format!("(KeyRef.slot ⟨{s}, by decide⟩)"),
            Self::Fixed(id) => format!("(KeyRef.fixed {id})"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ActionKeyRef {
    Bound(usize),
    Slot { primed: bool, slot_id: usize },
    Fixed(usize),
}

impl ActionKeyRef {
    pub(super) fn from_state(kref: KeyRef, primed: bool) -> Self {
        match kref {
            KeyRef::Bound(i) => Self::Bound(i),
            KeyRef::Slot(slot_id) => Self::Slot { primed, slot_id },
            KeyRef::Fixed(id) => Self::Fixed(id),
        }
    }

    pub(super) fn lean(self) -> String {
        match self {
            Self::Bound(i) => format!("(KeyRef2.bound {i})"),
            Self::Slot { primed, slot_id } => format!("(KeyRef2.slot {primed} ⟨{slot_id}, by decide⟩)"),
            Self::Fixed(id) => format!("(KeyRef2.fixed {id})"),
        }
    }
}

pub(super) fn validate_typed_groups(raw: &[SymGroup]) -> Option<(Vec<GroupInfo>, BTreeSet<Atom>)> {
    if raw.is_empty() || raw.len() > super::super::AUTOSYM_MAX_GROUPS {
        return None;
    }
    let mut groups = Vec::with_capacity(raw.len());
    let mut all_keys = BTreeSet::new();
    let mut order: u128 = 1;
    for g in raw {
        if !(2..=super::super::AUTOSYM_MAX_KEYS).contains(&g.keys.len()) || g.source_def.is_some() {
            return None;
        }
        let keys: BTreeSet<Atom> = g
            .keys
            .iter()
            .map(|k| match g.kind {
                SymGroupKind::Model => Some(Atom::Model(k.as_str().into())),
                SymGroupKind::Str => Some(Atom::Str(k.as_str().into())),
                SymGroupKind::Int => None,
            })
            .collect::<Option<_>>()?;
        if keys.len() != g.keys.len() || !domain::compatible(&keys) || !all_keys.is_disjoint(&keys) {
            return None;
        }
        order = order.checked_mul((1..=g.keys.len() as u128).product())?;
        if order > super::super::AUTOSYM_MAX_ORDER {
            return None;
        }
        all_keys.extend(keys.iter().cloned());
        groups.push(GroupInfo { size: keys.len(), keys });
    }
    Some((groups, all_keys))
}

pub(super) fn group_mask_exact(groups: &[GroupInfo], set: &BTreeSet<Atom>) -> Option<(GroupMask, BTreeSet<Atom>)> {
    let mut mask: GroupMask = 0;
    let mut rest = set.clone();
    for (gi, g) in groups.iter().enumerate() {
        if g.keys.is_subset(set) {
            mask |= 1 << gi;
            for k in &g.keys {
                rest.remove(k);
            }
        } else if !g.keys.is_disjoint(set) {
            return None;
        }
    }
    Some((mask, rest))
}

pub(super) fn mask_atoms_domain(groups: &[GroupInfo], mask: GroupMask) -> Domain {
    let mut atoms = BTreeSet::new();
    for (gi, g) in groups.iter().enumerate() {
        if (mask & (1 << gi)) != 0 {
            atoms.extend(g.keys.iter().cloned());
        }
    }
    Domain::Atoms(atoms)
}

/// Domain inference is a trusted lowering layer, not an invariant assumption.
pub(super) fn independent(d: &Domain, keys: &BTreeSet<Atom>) -> bool {
    match d {
        Domain::Bottom | Domain::Integer(_) => true,
        Domain::Top | Domain::Mapping(_) => false,
        Domain::Atoms(a) => a.is_disjoint(keys),
        Domain::Set(d) | Domain::Seq(d) => independent(d, keys),
        Domain::Record(fs) => fs.iter().all(|(name, d)| !keys.contains(&Atom::Str(name.clone())) && independent(d, keys)),
        Domain::Records(rs) => {
            rs.iter().all(|fs| fs.iter().all(|(name, d)| !keys.contains(&Atom::Str(name.clone())) && independent(d, keys)))
        }
        Domain::Function(ks, d) => ks.is_disjoint(keys) && independent(d, keys),
    }
}

fn cfg_value_mentions_moved_atom(v: &CfgValue, all_keys: &BTreeSet<Atom>) -> bool {
    match v {
        CfgValue::ModelValue(m) => all_keys.contains(&Atom::Model(m.as_str().into())),
        CfgValue::Str(s) => all_keys.contains(&Atom::Str(s.as_str().into())),
        CfgValue::Set(es) | CfgValue::Tuple(es) => es.iter().any(|e| cfg_value_mentions_moved_atom(e, all_keys)),
        CfgValue::Int(_) | CfgValue::Bool(_) => false,
    }
}

/// True when the single HIR node `e` directly names a moved `Atom::Str` literal,
/// a record field colliding with a moved `Atom::Str` key, or a `.cfg` literal
/// containing a moved key. Used to keep semantic leaves key-free when `Str`
/// scalarset groups are active.
pub(super) fn expr_node_mentions_moved_str_or_field(e: &Expr, all_keys: &BTreeSet<Atom>) -> bool {
    match &*e.kind {
        ExprKind::Str(s) => all_keys.contains(&Atom::Str(s.clone())),
        ExprKind::Field { field, .. } => all_keys.contains(&Atom::Str(field.clone())),
        ExprKind::Record(fs) | ExprKind::RecordSet(fs) => fs.iter().any(|(name, _)| all_keys.contains(&Atom::Str(name.clone()))),
        ExprKind::Except { updates, .. } => updates
            .iter()
            .any(|(path, _)| path.iter().any(|seg| matches!(seg, ExceptKey::Field(f) if all_keys.contains(&Atom::Str(f.clone()))))),
        ExprKind::CfgLiteral(val) => cfg_value_mentions_moved_atom(val, all_keys),
        _ => false,
    }
}

/// Recursive counterpart of [`expr_node_mentions_moved_str_or_field`] for
/// subexpressions validated without traversing `mask`.
pub(super) fn expr_mentions_moved_str_or_field(e: &Expr, all_keys: &BTreeSet<Atom>) -> bool {
    if expr_node_mentions_moved_str_or_field(e, all_keys) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |child| {
        if !found {
            found = expr_mentions_moved_str_or_field(child, all_keys);
        }
    });
    found
}

/// Runtime symmetry uses TLC's partial comparison (`cmp_tlc`) to select a canonical
/// representative, so values at each permuted slot must be mutually comparable.
pub(super) fn comparable(d: &Domain) -> bool {
    match d {
        Domain::Bottom | Domain::Integer(_) => true,
        Domain::Top | Domain::Mapping(_) => false,
        Domain::Atoms(a) => domain::atoms_mutually_comparable(a),
        Domain::Set(d) | Domain::Seq(d) => comparable(d),
        Domain::Record(fs) => fs.values().all(comparable),
        Domain::Records(rs) => {
            rs.iter().all(|fs| fs.values().all(comparable))
                && rs.iter().enumerate().all(|(i, a)| {
                    rs[i + 1..].iter().all(|b| {
                        a.len() != b.len()
                            || a.iter().all(|(k, va)| match b.get(k) {
                                Some(vb) => comparable(&va.join(vb)),
                                None => true,
                            })
                    })
                })
        }
        Domain::Function(ks, d) => domain::atoms_mutually_comparable(ks) && comparable(d),
    }
}

/// Structural interning table for key-free fixed [`Atom`]s, mapping equal atoms
/// to a single dense `KeyRef::Fixed(id)` without relying on `Debug` formatting.
#[derive(Default)]
pub(super) struct FixedAtomInterner {
    atoms: Vec<Atom>,
    index: BTreeMap<Atom, usize>,
}

impl FixedAtomInterner {
    pub(super) fn intern(&mut self, atom: Atom) -> usize {
        if let Some(&id) = self.index.get(&atom) {
            return id;
        }
        let id = self.atoms.len();
        self.index.insert(atom.clone(), id);
        self.atoms.push(atom);
        id
    }

    pub(super) fn as_slice(&self) -> &[Atom] {
        &self.atoms
    }
}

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
