//! Shared symmetry-group validation, key reference IR, and domain independence/comparability
//! helpers used by both `keyed` and `choose_sym`.

use super::domain::{self, Atom, Domain};
use super::{SymGroup, SymGroupKind};
use crate::{hir::*, visit};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use tlx_front::cfg::CfgValue;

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
    if raw.is_empty() || raw.len() > super::AUTOSYM_MAX_GROUPS {
        return None;
    }
    let mut groups = Vec::with_capacity(raw.len());
    let mut all_keys = BTreeSet::new();
    let mut order: u128 = 1;
    for g in raw {
        if !(2..=super::AUTOSYM_MAX_KEYS).contains(&g.keys.len()) || g.source_def.is_some() {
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
        let fact = (1..=g.keys.len() as u128).product::<u128>();
        order = order.checked_mul(fact)?;
        if order > super::AUTOSYM_MAX_ORDER {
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

/// Compute the exact order of the permutation subgroup generated by flat
/// index permutations over `0..universe` via bounded BFS closure, returning
/// `None` if `|<generators>| > max_order` (or `max_order == 0`).
pub fn bounded_perm_group_order(universe: usize, generators: &[Vec<usize>], max_order: usize) -> Option<usize> {
    if max_order == 0 {
        return None;
    }
    let id: Vec<usize> = (0..universe).collect();
    let mut visited: HashSet<Vec<usize>> = HashSet::from([id.clone()]);
    let mut queue: VecDeque<Vec<usize>> = VecDeque::from([id]);
    while let Some(cur) = queue.pop_front() {
        for gen in generators {
            let next: Vec<usize> = cur.iter().map(|&x| gen[x]).collect();
            if visited.insert(next.clone()) {
                if visited.len() > max_order {
                    return None;
                }
                queue.push_back(next);
            }
        }
    }
    Some(visited.len())
}
