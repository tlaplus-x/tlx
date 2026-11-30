//! Pure bounded closed-constant evaluator for `SubgroupSymCertificate`.
//!
//! Evaluates closed normalized HIR expressions that reference moved scalarset
//! keys (for example coupled mappings `c1 :> k1 @@ c2 :> k2`, directed/undirected
//! ring neighbor maps `[n \in Node |-> CASE ...]`, or edge sets) into finite
//! `ConstVal` values matching `SubgroupSymRule.ConstVal` in Lean.
//!
//! Also infers exact finite `Shape`s for `TotalityChecker` so `AtAt` chains and
//! closed `CASE`-without-`OTHER` constant definitions carry `exact_dom: true`
//! whenever their finite domain covers the inferred domain shape completely.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use super::{AtomKey, GroupInfo, GroupMask, MovedKeys};
use crate::optimize::phase::sym_totality::{MvType, Shape};
use crate::optimize::phase::SymGroupKind;
use crate::{builtins::Builtin as B, hir::*};

const MAX_EVAL_STEPS: usize = 20_000;
const MAX_CONST_NODES: usize = 1024;
const MAX_CONST_DEPTH: usize = 16;
const MAX_SET_CARD: usize = 256;

/// Canonical closed finite value matching `SubgroupSymRule.ConstVal`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum ConstVal {
    Atom(AtomKey),
    Key(usize, usize),
    Seq(Vec<ConstVal>),
    Set(BTreeSet<ConstVal>),
    Fn(BTreeMap<ConstVal, ConstVal>),
}

impl ConstVal {
    pub(in crate::optimize::phase) fn node_count(&self) -> usize {
        match self {
            Self::Atom(_) | Self::Key(_, _) => 1,
            Self::Seq(xs) => 1usize.saturating_add(xs.iter().map(Self::node_count).sum()),
            Self::Set(xs) => 1usize.saturating_add(xs.iter().map(Self::node_count).sum()),
            Self::Fn(ps) => 1usize.saturating_add(ps.iter().map(|(k, v)| k.node_count().saturating_add(v.node_count())).sum()),
        }
    }

    pub(in crate::optimize::phase) fn depth(&self) -> usize {
        match self {
            Self::Atom(_) | Self::Key(_, _) => 0,
            Self::Seq(xs) => 1 + xs.iter().map(Self::depth).max().unwrap_or(0),
            Self::Set(xs) => 1 + xs.iter().map(Self::depth).max().unwrap_or(0),
            Self::Fn(ps) => 1 + ps.iter().map(|(k, v)| k.depth().max(v.depth())).max().unwrap_or(0),
        }
    }

    pub(in crate::optimize::phase) fn used_groups(&self) -> GroupMask {
        match self {
            Self::Atom(_) => 0,
            Self::Key(g, _) => 1u16 << *g,
            Self::Seq(xs) => xs.iter().fold(0, |m, x| m | x.used_groups()),
            Self::Set(xs) => xs.iter().fold(0, |m, x| m | x.used_groups()),
            Self::Fn(ps) => ps.iter().fold(0, |m, (k, v)| m | k.used_groups() | v.used_groups()),
        }
    }

    pub(in crate::optimize::phase) fn rename(&self, gen: &[Vec<usize>]) -> Self {
        match self {
            Self::Atom(a) => Self::Atom(a.clone()),
            Self::Key(g, i) => Self::Key(*g, gen[*g][*i]),
            Self::Seq(xs) => Self::Seq(xs.iter().map(|x| x.rename(gen)).collect()),
            Self::Set(xs) => Self::Set(xs.iter().map(|x| x.rename(gen)).collect()),
            Self::Fn(ps) => Self::Fn(ps.iter().map(|(k, v)| (k.rename(gen), v.rename(gen))).collect()),
        }
    }

    pub(in crate::optimize::phase) fn fixed_by(&self, gen: &[Vec<usize>]) -> bool {
        self.rename(gen) == *self
    }

    /// Render this value as a `SubgroupSymRule.ConstVal groupSizes` Lean term,
    /// interning key-free atoms via `atom_id`.
    pub(in crate::optimize::phase) fn to_lean(&self, atom_id: &mut impl FnMut(AtomKey) -> usize) -> String {
        match self {
            Self::Atom(a) => format!("(RawVal.atom (ConstAtom.id {}))", atom_id(a.clone())),
            Self::Key(g, i) => format!("(RawVal.key ⟨⟨{g}, by decide⟩, ⟨{i}, by decide⟩⟩)"),
            Self::Seq(xs) => {
                let items: Vec<String> = xs.iter().map(|x| x.to_lean(atom_id)).collect();
                format!("(RawVal.seq [{}])", items.join(", "))
            }
            Self::Set(xs) => {
                let items: Vec<String> = xs.iter().map(|x| x.to_lean(atom_id)).collect();
                format!("(RawVal.set [{}])", items.join(", "))
            }
            Self::Fn(ps) => {
                let items: Vec<String> = ps.iter().map(|(k, v)| format!("({}, {})", k.to_lean(atom_id), v.to_lean(atom_id))).collect();
                format!("(RawVal.fn [{}])", items.join(", "))
            }
        }
    }
}

/// True iff `e` has no state variables, no primed/action constructs, and no
/// free locals or free `@`.
pub(in crate::optimize::phase) fn is_closed_expr(e: &Expr) -> bool {
    let mut bound = Vec::new();
    is_closed_rec(e, &mut bound, false)
}

fn is_closed_rec(e: &Expr, bound: &mut Vec<LocalId>, allow_at: bool) -> bool {
    match &*e.kind {
        ExprKind::Num(_) | ExprKind::Decimal(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Const(_) | ExprKind::CfgLiteral(_) => {
            true
        }
        ExprKind::Var(_) | ExprKind::InstVar { .. } | ExprKind::BoxAction { .. } | ExprKind::AngleAction { .. } => false,
        ExprKind::Local(l) => bound.contains(l),
        ExprKind::At => allow_at,
        ExprKind::Tuple(es) | ExprKind::SetEnum(es) | ExprKind::And(es) | ExprKind::Or(es) => {
            es.iter().all(|x| is_closed_rec(x, bound, allow_at))
        }
        ExprKind::Record(fs) | ExprKind::RecordSet(fs) => fs.iter().all(|(_, v)| is_closed_rec(v, bound, allow_at)),
        ExprKind::Field { record, .. } => is_closed_rec(record, bound, allow_at),
        ExprKind::FnApp { func, args } => is_closed_rec(func, bound, allow_at) && args.iter().all(|a| is_closed_rec(a, bound, allow_at)),
        ExprKind::FnSet { domain, range } => is_closed_rec(domain, bound, allow_at) && is_closed_rec(range, bound, allow_at),
        ExprKind::If { cond, then, els } => {
            is_closed_rec(cond, bound, allow_at) && is_closed_rec(then, bound, allow_at) && is_closed_rec(els, bound, allow_at)
        }
        ExprKind::Case { arms, other } => {
            arms.iter().all(|(c, b)| is_closed_rec(c, bound, allow_at) && is_closed_rec(b, bound, allow_at))
                && other.as_ref().is_none_or(|o| is_closed_rec(o, bound, allow_at))
        }
        ExprKind::Except { base, updates } => {
            if !is_closed_rec(base, bound, allow_at) {
                return false;
            }
            for (path, value) in updates {
                for key in path {
                    if let ExceptKey::Index(ixs) = key {
                        if !ixs.iter().all(|x| is_closed_rec(x, bound, allow_at)) {
                            return false;
                        }
                    }
                }
                if !is_closed_rec(value, bound, true) {
                    return false;
                }
            }
            true
        }
        ExprKind::SetFilter { bound: b, pred } => {
            if !is_closed_rec(&b.set, bound, allow_at) {
                return false;
            }
            let mark = bound.len();
            bound.extend(b.vars.locals());
            let ok = is_closed_rec(pred, bound, allow_at);
            bound.truncate(mark);
            ok
        }
        ExprKind::SetMap { expr, bounds } | ExprKind::FnConstruct { bounds, body: expr } => {
            let mark = bound.len();
            for b in bounds {
                if !is_closed_rec(&b.set, bound, allow_at) {
                    bound.truncate(mark);
                    return false;
                }
                bound.extend(b.vars.locals());
            }
            let ok = is_closed_rec(expr, bound, allow_at);
            bound.truncate(mark);
            ok
        }
        ExprKind::Quant { bounds, body, .. } => {
            let mark = bound.len();
            for b in bounds {
                if !is_closed_rec(&b.set, bound, allow_at) {
                    bound.truncate(mark);
                    return false;
                }
                bound.extend(b.vars.locals());
            }
            let ok = is_closed_rec(body, bound, allow_at);
            bound.truncate(mark);
            ok
        }
        ExprKind::Builtin { op, args } => {
            if matches!(op, B::Prime | B::Unchanged) {
                return false;
            }
            args.iter().all(|a| is_closed_rec(a, bound, allow_at))
        }
        _ => false,
    }
}

/// Evaluate a closed normalized HIR expression into a bounded [`ConstVal`],
/// optionally lifting orbit-complete `SymGroupKind::Int` scalarset leaf positions
/// to `ConstVal::Key(g, idx)` whenever `subgroup_generators` is supplied and the
/// lifted value is stabilized by every generator.
pub(in crate::optimize::phase) fn eval_closed_const_lifted<'a, 'c>(
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    resolve_const: &dyn Fn(ConstId) -> Option<&'c CfgValue>,
    subgroup_generators: Option<&[Vec<Vec<usize>>]>,
    e: &Expr,
) -> Option<ConstVal> {
    let val = eval_closed_const(groups, all_keys, resolve_const, e)?;
    let Some(gens) = subgroup_generators else {
        return Some(val);
    };
    if !groups.iter().any(|g| g.kind == SymGroupKind::Int) {
        return Some(val);
    }
    Some(lift_int_keys_for_generators(val, groups, gens))
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum PosStep {
    SeqIdx(usize),
    SetElem,
    FnDom,
    FnRange,
    RecField(Arc<str>),
}

fn is_record_map(m: &BTreeMap<ConstVal, ConstVal>) -> bool {
    !m.is_empty() && m.keys().all(|k| matches!(k, ConstVal::Atom(AtomKey::Str(_))))
}

fn collect_pos_leaves(val: &ConstVal, path: &mut Vec<PosStep>, out: &mut BTreeMap<Vec<PosStep>, Vec<Option<i32>>>) {
    match val {
        ConstVal::Atom(AtomKey::Int(n)) => {
            out.entry(path.clone()).or_default().push(i32::try_from(*n).ok());
        }
        ConstVal::Atom(_) | ConstVal::Key(_, _) => {
            out.entry(path.clone()).or_default().push(None);
        }
        ConstVal::Seq(xs) => {
            for (i, x) in xs.iter().enumerate() {
                path.push(PosStep::SeqIdx(i));
                collect_pos_leaves(x, path, out);
                path.pop();
            }
        }
        ConstVal::Set(xs) => {
            path.push(PosStep::SetElem);
            for x in xs {
                collect_pos_leaves(x, path, out);
            }
            path.pop();
        }
        ConstVal::Fn(map) => {
            if is_record_map(map) {
                for (k, v) in map {
                    let ConstVal::Atom(AtomKey::Str(f)) = k else { unreachable!() };
                    path.push(PosStep::RecField(f.clone()));
                    collect_pos_leaves(v, path, out);
                    path.pop();
                }
            } else {
                path.push(PosStep::FnDom);
                for k in map.keys() {
                    collect_pos_leaves(k, path, out);
                }
                path.pop();
                path.push(PosStep::FnRange);
                for v in map.values() {
                    collect_pos_leaves(v, path, out);
                }
                path.pop();
            }
        }
    }
}

fn is_nontrivial_orbit_union(gi: usize, indices: &BTreeSet<usize>, gens: &[Vec<Vec<usize>>]) -> bool {
    if indices.is_empty() {
        return false;
    }
    let mut any_moved = false;
    for gen in gens {
        let Some(table) = gen.get(gi) else { return false };
        for &idx in indices {
            let Some(&img) = table.get(idx) else { return false };
            if !indices.contains(&img) {
                return false;
            }
            if img != idx {
                any_moved = true;
            }
        }
    }
    any_moved
}

fn apply_int_lift(val: &ConstVal, path: &mut Vec<PosStep>, lifts: &BTreeMap<Vec<PosStep>, usize>, groups: &[GroupInfo]) -> ConstVal {
    match val {
        ConstVal::Atom(AtomKey::Int(n)) => {
            if let Some(&gi) = lifts.get(path) {
                if let Ok(k) = i32::try_from(*n) {
                    if let Some(pos) = groups[gi].int_keys.iter().position(|&x| x == k) {
                        return ConstVal::Key(gi, pos);
                    }
                }
            }
            val.clone()
        }
        ConstVal::Atom(_) | ConstVal::Key(_, _) => val.clone(),
        ConstVal::Seq(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for (i, x) in xs.iter().enumerate() {
                path.push(PosStep::SeqIdx(i));
                out.push(apply_int_lift(x, path, lifts, groups));
                path.pop();
            }
            ConstVal::Seq(out)
        }
        ConstVal::Set(xs) => {
            path.push(PosStep::SetElem);
            let out = xs.iter().map(|x| apply_int_lift(x, path, lifts, groups)).collect();
            path.pop();
            ConstVal::Set(out)
        }
        ConstVal::Fn(map) => {
            let mut out = BTreeMap::new();
            if is_record_map(map) {
                for (k, v) in map {
                    let ConstVal::Atom(AtomKey::Str(f)) = k else { unreachable!() };
                    path.push(PosStep::RecField(f.clone()));
                    let lv = apply_int_lift(v, path, lifts, groups);
                    path.pop();
                    out.insert(k.clone(), lv);
                }
            } else {
                for (k, v) in map {
                    path.push(PosStep::FnDom);
                    let lk = apply_int_lift(k, path, lifts, groups);
                    path.pop();
                    path.push(PosStep::FnRange);
                    let lv = apply_int_lift(v, path, lifts, groups);
                    path.pop();
                    out.insert(lk, lv);
                }
            }
            ConstVal::Fn(out)
        }
    }
}

fn lift_int_keys_for_generators(val: ConstVal, groups: &[GroupInfo], gens: &[Vec<Vec<usize>>]) -> ConstVal {
    let mut leaves: BTreeMap<Vec<PosStep>, Vec<Option<i32>>> = BTreeMap::new();
    let mut path = Vec::new();
    collect_pos_leaves(&val, &mut path, &mut leaves);
    let mut lifts: BTreeMap<Vec<PosStep>, usize> = BTreeMap::new();
    for (pos, vals) in leaves {
        let Some(ints) = vals.into_iter().collect::<Option<Vec<i32>>>() else { continue };
        if ints.is_empty() {
            continue;
        }
        for (gi, g) in groups.iter().enumerate() {
            if g.kind != SymGroupKind::Int {
                continue;
            }
            if !ints.iter().all(|k| g.int_key_set.contains(k)) {
                continue;
            }
            let indices: BTreeSet<usize> = ints.iter().filter_map(|k| g.int_keys.iter().position(|x| x == k)).collect();
            if is_nontrivial_orbit_union(gi, &indices, gens) {
                lifts.insert(pos, gi);
                break;
            }
        }
    }
    if lifts.is_empty() {
        return val;
    }
    let lifted = apply_int_lift(&val, &mut Vec::new(), &lifts, groups);
    if gens.iter().all(|g| lifted.fixed_by(g)) {
        lifted
    } else {
        val
    }
}

/// Evaluate a closed normalized HIR expression into a bounded [`ConstVal`].
/// Fails closed (`None`) on any open reference, unsupported construct, type
/// mismatch, arithmetic overflow, ambiguous `CASE`, or size/step budget limit.
pub(in crate::optimize::phase) fn eval_closed_const<'a, 'c>(
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    resolve_const: &dyn Fn(ConstId) -> Option<&'c CfgValue>,
    e: &Expr,
) -> Option<ConstVal> {
    if !is_closed_expr(e) {
        return None;
    }
    let mut ev = ConstEval { groups, all_keys, resolve_const, locals: Vec::new(), at_stack: Vec::new(), steps: MAX_EVAL_STEPS };
    let val = ev.eval(e)?;
    if val.node_count() > MAX_CONST_NODES || val.depth() > MAX_CONST_DEPTH {
        return None;
    }
    Some(val)
}

struct ConstEval<'a, 'b, 'c> {
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    resolve_const: &'b dyn Fn(ConstId) -> Option<&'c CfgValue>,
    locals: Vec<(LocalId, ConstVal)>,
    at_stack: Vec<ConstVal>,
    steps: usize,
}

impl ConstEval<'_, '_, '_> {
    fn tick(&mut self) -> Option<()> {
        self.steps = self.steps.checked_sub(1)?;
        Some(())
    }

    fn lookup_key(&self, kind: SymGroupKind, name: &str) -> Option<(usize, usize)> {
        for (gi, g) in self.groups.iter().enumerate() {
            if g.kind == kind {
                if let Some(pos) = g.keys.iter().position(|k| k.as_ref() == name) {
                    return Some((gi, pos));
                }
            }
        }
        None
    }

    fn eval_cfg(&mut self, v: &CfgValue) -> Option<ConstVal> {
        self.tick()?;
        match v {
            CfgValue::Int(n) => Some(ConstVal::Atom(AtomKey::Int(i128::from(*n)))),
            CfgValue::Bool(b) => Some(ConstVal::Atom(AtomKey::Bool(*b))),
            CfgValue::Str(s) => {
                if let Some((gi, idx)) = self.lookup_key(SymGroupKind::Str, s.as_str()) {
                    Some(ConstVal::Key(gi, idx))
                } else if self.all_keys.contains_str(s.as_str()) {
                    None
                } else {
                    Some(ConstVal::Atom(AtomKey::Str(Arc::from(s.as_str()))))
                }
            }
            CfgValue::ModelValue(m) => {
                if let Some((gi, idx)) = self.lookup_key(SymGroupKind::Model, m.as_str()) {
                    Some(ConstVal::Key(gi, idx))
                } else if self.all_keys.contains_model(m.as_str()) {
                    None
                } else {
                    Some(ConstVal::Atom(AtomKey::Model(Arc::from(m.as_str()))))
                }
            }
            CfgValue::Tuple(es) => {
                let xs: Vec<_> = es.iter().map(|x| self.eval_cfg(x)).collect::<Option<_>>()?;
                Some(ConstVal::Seq(xs))
            }
            CfgValue::Set(es) => {
                if es.len() > MAX_SET_CARD {
                    return None;
                }
                let mut set = BTreeSet::new();
                for x in es {
                    let vx = self.eval_cfg(x)?;
                    self.insert_checked(&mut set, vx)?;
                }
                Some(ConstVal::Set(set))
            }
        }
    }

    fn insert_checked(&self, set: &mut BTreeSet<ConstVal>, v: ConstVal) -> Option<()> {
        if set.len() >= MAX_SET_CARD {
            return None;
        }
        if let Some(first) = set.first() {
            if !self.vals_comparable(first, &v) {
                return None;
            }
        }
        // Check structural equality (handles Seq vs 1..n Fn) before inserting.
        for existing in set.iter() {
            if self.vals_eq(existing, &v)? {
                return Some(());
            }
        }
        set.insert(v);
        Some(())
    }

    fn eval(&mut self, e: &Expr) -> Option<ConstVal> {
        self.tick()?;
        match &*e.kind {
            ExprKind::Num(n) => {
                i32::try_from(*n).ok()?;
                Some(ConstVal::Atom(AtomKey::Int(*n)))
            }
            ExprKind::Bool(b) => Some(ConstVal::Atom(AtomKey::Bool(*b))),
            ExprKind::Str(s) => {
                if let Some((gi, idx)) = self.lookup_key(SymGroupKind::Str, s) {
                    Some(ConstVal::Key(gi, idx))
                } else if self.all_keys.contains_str(s) {
                    None
                } else {
                    Some(ConstVal::Atom(AtomKey::Str(s.clone())))
                }
            }
            ExprKind::Decimal(d) => Some(ConstVal::Atom(AtomKey::Decimal(d.clone()))),
            ExprKind::Const(cid) => {
                let v = (self.resolve_const)(*cid)?;
                self.eval_cfg(v)
            }
            ExprKind::CfgLiteral(v) => self.eval_cfg(v),
            ExprKind::Local(l) => self.locals.iter().rev().find(|(id, _)| id == l).map(|(_, v)| v.clone()),
            ExprKind::At => self.at_stack.last().cloned(),
            ExprKind::Tuple(es) => {
                let xs: Vec<_> = es.iter().map(|x| self.eval(x)).collect::<Option<_>>()?;
                Some(ConstVal::Seq(xs))
            }
            ExprKind::SetEnum(es) => {
                if es.len() > MAX_SET_CARD {
                    return None;
                }
                let mut set = BTreeSet::new();
                for x in es {
                    let vx = self.eval(x)?;
                    self.insert_checked(&mut set, vx)?;
                }
                Some(ConstVal::Set(set))
            }
            ExprKind::Record(fields) => {
                let mut map = BTreeMap::new();
                for (name, val) in fields {
                    if self.all_keys.contains_str(name) {
                        return None;
                    }
                    let v = self.eval(val)?;
                    map.insert(ConstVal::Atom(AtomKey::Str(name.clone())), v);
                }
                Some(ConstVal::Fn(map))
            }
            ExprKind::Field { record, field } => {
                if self.all_keys.contains_str(field) {
                    return None;
                }
                let rec = self.eval(record)?;
                let ConstVal::Fn(map) = rec else { return None };
                map.get(&ConstVal::Atom(AtomKey::Str(field.clone()))).cloned()
            }
            ExprKind::FnApp { func, args } => {
                let f = self.eval(func)?;
                let arg = if args.len() == 1 {
                    self.eval(&args[0])?
                } else {
                    let items: Vec<_> = args.iter().map(|a| self.eval(a)).collect::<Option<_>>()?;
                    ConstVal::Seq(items)
                };
                self.apply_fn(&f, &arg)
            }
            ExprKind::FnConstruct { bounds, body } => self.eval_fn_construct(bounds, body),
            ExprKind::SetFilter { bound, pred } => {
                let ConstVal::Set(dom) = self.eval(&bound.set)? else { return None };
                let mut out = BTreeSet::new();
                for elem in dom {
                    let mark = self.locals.len();
                    if !self.bind_vars(&bound.vars, &elem) {
                        self.locals.truncate(mark);
                        return None;
                    }
                    let keep = self.eval_bool(pred);
                    self.locals.truncate(mark);
                    if keep? {
                        out.insert(elem);
                    }
                }
                Some(ConstVal::Set(out))
            }
            ExprKind::SetMap { expr, bounds } => self.eval_set_map(expr, bounds),
            ExprKind::Except { base, updates } => {
                let mut cur = self.eval(base)?;
                for (path, value) in updates {
                    cur = self.apply_except(cur, path, value)?;
                }
                Some(cur)
            }
            ExprKind::If { cond, then, els } => {
                if self.eval_bool(cond)? {
                    self.eval(then)
                } else {
                    self.eval(els)
                }
            }
            ExprKind::Case { arms, other } => {
                let mut matched: Option<&Expr> = None;
                for (cond, body) in arms {
                    if self.eval_bool(cond)? {
                        // TLA+ CASE is non-deterministic when two guards hold; fail closed.
                        if matched.is_some() {
                            return None;
                        }
                        matched = Some(body);
                    }
                }
                if let Some(body) = matched {
                    self.eval(body)
                } else {
                    self.eval(other.as_ref()?)
                }
            }
            ExprKind::And(es) => {
                for x in es {
                    if !self.eval_bool(x)? {
                        return Some(ConstVal::Atom(AtomKey::Bool(false)));
                    }
                }
                Some(ConstVal::Atom(AtomKey::Bool(true)))
            }
            ExprKind::Or(es) => {
                for x in es {
                    if self.eval_bool(x)? {
                        return Some(ConstVal::Atom(AtomKey::Bool(true)));
                    }
                }
                Some(ConstVal::Atom(AtomKey::Bool(false)))
            }
            ExprKind::Quant { kind, bounds, body } => {
                let b = self.eval_quant(*kind, bounds, body)?;
                Some(ConstVal::Atom(AtomKey::Bool(b)))
            }
            ExprKind::Builtin { op, args } => self.eval_builtin(*op, args),
            _ => None,
        }
    }

    fn eval_bool(&mut self, e: &Expr) -> Option<bool> {
        match self.eval(e)? {
            ConstVal::Atom(AtomKey::Bool(b)) => Some(b),
            _ => None,
        }
    }

    fn eval_int(&mut self, e: &Expr) -> Option<i32> {
        match self.eval(e)? {
            ConstVal::Atom(AtomKey::Int(n)) => i32::try_from(n).ok(),
            _ => None,
        }
    }

    fn bind_vars(&mut self, vars: &BoundVars, elem: &ConstVal) -> bool {
        match vars {
            BoundVars::Many(ids) if ids.len() == 1 => {
                self.locals.push((ids[0], elem.clone()));
                true
            }
            BoundVars::Tuple(ids) => {
                let ConstVal::Seq(parts) = elem else { return false };
                if parts.len() != ids.len() {
                    return false;
                }
                for (&id, part) in ids.iter().zip(parts) {
                    self.locals.push((id, part.clone()));
                }
                true
            }
            _ => false,
        }
    }

    fn eval_quant(&mut self, kind: QuantKind, bounds: &[Bound], body: &Expr) -> Option<bool> {
        if bounds.is_empty() {
            return self.eval_bool(body);
        }
        let b = &bounds[0];
        let rest = &bounds[1..];
        let ConstVal::Set(dom) = self.eval(&b.set)? else { return None };
        match &b.vars {
            BoundVars::Many(ids) => self.eval_quant_many(kind, ids, &dom, rest, body),
            BoundVars::Tuple(_) => {
                for elem in &dom {
                    let mark = self.locals.len();
                    if !self.bind_vars(&b.vars, elem) {
                        self.locals.truncate(mark);
                        return None;
                    }
                    let r = self.eval_quant(kind, rest, body);
                    self.locals.truncate(mark);
                    match (kind, r?) {
                        (QuantKind::Forall, false) => return Some(false),
                        (QuantKind::Exists, true) => return Some(true),
                        _ => {}
                    }
                }
                Some(kind == QuantKind::Forall)
            }
        }
    }

    fn eval_quant_many(&mut self, kind: QuantKind, ids: &[LocalId], dom: &BTreeSet<ConstVal>, rest: &[Bound], body: &Expr) -> Option<bool> {
        let Some((&first, tail)) = ids.split_first() else {
            return self.eval_quant(kind, rest, body);
        };
        for elem in dom {
            self.locals.push((first, elem.clone()));
            let r = self.eval_quant_many(kind, tail, dom, rest, body);
            self.locals.pop();
            match (kind, r?) {
                (QuantKind::Forall, false) => return Some(false),
                (QuantKind::Exists, true) => return Some(true),
                _ => {}
            }
        }
        Some(kind == QuantKind::Forall)
    }

    fn eval_set_map(&mut self, expr: &Expr, bounds: &[Bound]) -> Option<ConstVal> {
        let mut out = BTreeSet::new();
        self.eval_set_map_rec(expr, bounds, &mut out)?;
        Some(ConstVal::Set(out))
    }

    fn eval_set_map_rec(&mut self, expr: &Expr, bounds: &[Bound], out: &mut BTreeSet<ConstVal>) -> Option<()> {
        if bounds.is_empty() {
            let v = self.eval(expr)?;
            return self.insert_checked(out, v);
        }
        let b = &bounds[0];
        let rest = &bounds[1..];
        let ConstVal::Set(dom) = self.eval(&b.set)? else { return None };
        match &b.vars {
            BoundVars::Many(ids) => self.eval_set_map_many(ids, &dom, rest, expr, out),
            BoundVars::Tuple(_) => {
                for elem in &dom {
                    let mark = self.locals.len();
                    if !self.bind_vars(&b.vars, elem) {
                        self.locals.truncate(mark);
                        return None;
                    }
                    let r = self.eval_set_map_rec(expr, rest, out);
                    self.locals.truncate(mark);
                    r?;
                }
                Some(())
            }
        }
    }

    fn eval_set_map_many(
        &mut self,
        ids: &[LocalId],
        dom: &BTreeSet<ConstVal>,
        rest: &[Bound],
        expr: &Expr,
        out: &mut BTreeSet<ConstVal>,
    ) -> Option<()> {
        let Some((&first, tail)) = ids.split_first() else {
            return self.eval_set_map_rec(expr, rest, out);
        };
        for elem in dom {
            self.locals.push((first, elem.clone()));
            let r = self.eval_set_map_many(tail, dom, rest, expr, out);
            self.locals.pop();
            r?;
        }
        Some(())
    }

    fn eval_fn_construct(&mut self, bounds: &[Bound], body: &Expr) -> Option<ConstVal> {
        let total_slots: usize = bounds
            .iter()
            .map(|b| match &b.vars {
                BoundVars::Many(ids) => ids.len(),
                BoundVars::Tuple(_) => 1,
            })
            .sum();
        if total_slots == 0 {
            return None;
        }
        let mut map = BTreeMap::new();
        let mut key_parts = Vec::with_capacity(total_slots);
        self.eval_fn_construct_rec(bounds, body, total_slots, &mut key_parts, &mut map)?;
        Some(ConstVal::Fn(map))
    }

    fn eval_fn_construct_rec(
        &mut self,
        bounds: &[Bound],
        body: &Expr,
        total_slots: usize,
        key_parts: &mut Vec<ConstVal>,
        out: &mut BTreeMap<ConstVal, ConstVal>,
    ) -> Option<()> {
        if bounds.is_empty() {
            if out.len() >= MAX_SET_CARD {
                return None;
            }
            let key = if total_slots == 1 { key_parts[0].clone() } else { ConstVal::Seq(key_parts.clone()) };
            if let Some(first_key) = out.keys().next() {
                if !self.vals_comparable(first_key, &key) {
                    return None;
                }
            }
            let val = self.eval(body)?;
            out.insert(key, val);
            return Some(());
        }
        let b = &bounds[0];
        let rest = &bounds[1..];
        let ConstVal::Set(dom) = self.eval(&b.set)? else { return None };
        match &b.vars {
            BoundVars::Many(ids) => self.eval_fn_construct_many(ids, &dom, rest, body, total_slots, key_parts, out),
            BoundVars::Tuple(_) => {
                for elem in &dom {
                    let mark = self.locals.len();
                    if !self.bind_vars(&b.vars, elem) {
                        self.locals.truncate(mark);
                        return None;
                    }
                    key_parts.push(elem.clone());
                    let r = self.eval_fn_construct_rec(rest, body, total_slots, key_parts, out);
                    key_parts.pop();
                    self.locals.truncate(mark);
                    r?;
                }
                Some(())
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_fn_construct_many(
        &mut self,
        ids: &[LocalId],
        dom: &BTreeSet<ConstVal>,
        rest: &[Bound],
        body: &Expr,
        total_slots: usize,
        key_parts: &mut Vec<ConstVal>,
        out: &mut BTreeMap<ConstVal, ConstVal>,
    ) -> Option<()> {
        let Some((&first, tail)) = ids.split_first() else {
            return self.eval_fn_construct_rec(rest, body, total_slots, key_parts, out);
        };
        for elem in dom {
            self.locals.push((first, elem.clone()));
            key_parts.push(elem.clone());
            let r = self.eval_fn_construct_many(tail, dom, rest, body, total_slots, key_parts, out);
            key_parts.pop();
            self.locals.pop();
            r?;
        }
        Some(())
    }

    fn apply_fn(&self, f: &ConstVal, arg: &ConstVal) -> Option<ConstVal> {
        match f {
            ConstVal::Fn(map) => {
                for (k, v) in map {
                    if self.vals_eq(k, arg)? {
                        return Some(v.clone());
                    }
                }
                None
            }
            ConstVal::Seq(xs) => {
                let ConstVal::Atom(AtomKey::Int(n)) = arg else { return None };
                let idx = usize::try_from(*n).ok()?;
                if idx == 0 || idx > xs.len() {
                    return None;
                }
                Some(xs[idx - 1].clone())
            }
            _ => None,
        }
    }

    fn apply_except(&mut self, cur: ConstVal, path: &[ExceptKey], rhs: &Expr) -> Option<ConstVal> {
        let Some((first, rest)) = path.split_first() else {
            self.at_stack.push(cur);
            let res = self.eval(rhs);
            self.at_stack.pop();
            return res;
        };
        let key = match first {
            ExceptKey::Field(name) => {
                if self.all_keys.contains_str(name) {
                    return None;
                }
                ConstVal::Atom(AtomKey::Str(name.clone()))
            }
            ExceptKey::Index(ixs) => {
                if ixs.len() == 1 {
                    self.eval(&ixs[0])?
                } else {
                    let items: Vec<_> = ixs.iter().map(|x| self.eval(x)).collect::<Option<_>>()?;
                    ConstVal::Seq(items)
                }
            }
        };
        match cur {
            ConstVal::Fn(mut map) => {
                let found = map.keys().find(|k| self.vals_eq(k, &key) == Some(true)).cloned();
                let Some(existing_key) = found else {
                    // Key outside domain: verify comparability and leave unchanged.
                    if let Some(first_k) = map.keys().next() {
                        if !self.vals_comparable(first_k, &key) {
                            return None;
                        }
                    }
                    return Some(ConstVal::Fn(map));
                };
                let old = map.remove(&existing_key)?;
                let updated = self.apply_except(old, rest, rhs)?;
                map.insert(existing_key, updated);
                Some(ConstVal::Fn(map))
            }
            ConstVal::Seq(mut xs) => {
                let ConstVal::Atom(AtomKey::Int(n)) = key else { return None };
                if let Ok(idx) = usize::try_from(n) {
                    if (1..=xs.len()).contains(&idx) {
                        let old = xs[idx - 1].clone();
                        xs[idx - 1] = self.apply_except(old, rest, rhs)?;
                    }
                }
                Some(ConstVal::Seq(xs))
            }
            _ => None,
        }
    }

    fn as_fn_map(&self, v: ConstVal) -> Option<BTreeMap<ConstVal, ConstVal>> {
        match v {
            ConstVal::Fn(m) => Some(m),
            ConstVal::Seq(xs) => {
                let mut m = BTreeMap::new();
                for (i, x) in xs.into_iter().enumerate() {
                    m.insert(ConstVal::Atom(AtomKey::Int((i + 1) as i128)), x);
                }
                Some(m)
            }
            _ => None,
        }
    }

    fn eval_builtin(&mut self, op: B, args: &[Expr]) -> Option<ConstVal> {
        match (op, args) {
            (B::TLCEval, [a]) => self.eval(a),
            (B::Boolean, []) => {
                let set = BTreeSet::from([ConstVal::Atom(AtomKey::Bool(false)), ConstVal::Atom(AtomKey::Bool(true))]);
                Some(ConstVal::Set(set))
            }
            (B::Not, [a]) => Some(ConstVal::Atom(AtomKey::Bool(!self.eval_bool(a)?))),
            (B::Implies, [a, b]) => {
                let pa = self.eval_bool(a)?;
                Some(ConstVal::Atom(AtomKey::Bool(!pa || self.eval_bool(b)?)))
            }
            (B::Equiv, [a, b]) => Some(ConstVal::Atom(AtomKey::Bool(self.eval_bool(a)? == self.eval_bool(b)?))),
            (B::Eq, [a, b]) => {
                let va = self.eval(a)?;
                let vb = self.eval(b)?;
                Some(ConstVal::Atom(AtomKey::Bool(self.vals_eq(&va, &vb)?)))
            }
            (B::Neq, [a, b]) => {
                let va = self.eval(a)?;
                let vb = self.eval(b)?;
                Some(ConstVal::Atom(AtomKey::Bool(!self.vals_eq(&va, &vb)?)))
            }
            (B::In, [a, s]) => {
                let va = self.eval(a)?;
                let ConstVal::Set(set) = self.eval(s)? else { return None };
                for elem in &set {
                    if self.vals_eq(&va, elem)? {
                        return Some(ConstVal::Atom(AtomKey::Bool(true)));
                    }
                }
                Some(ConstVal::Atom(AtomKey::Bool(false)))
            }
            (B::NotIn, [a, s]) => {
                let va = self.eval(a)?;
                let ConstVal::Set(set) = self.eval(s)? else { return None };
                for elem in &set {
                    if self.vals_eq(&va, elem)? {
                        return Some(ConstVal::Atom(AtomKey::Bool(false)));
                    }
                }
                Some(ConstVal::Atom(AtomKey::Bool(true)))
            }
            (B::SubsetEq, [a, b]) => {
                let ConstVal::Set(sa) = self.eval(a)? else { return None };
                let ConstVal::Set(sb) = self.eval(b)? else { return None };
                for x in &sa {
                    let mut found = false;
                    for y in &sb {
                        if self.vals_eq(x, y)? {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return Some(ConstVal::Atom(AtomKey::Bool(false)));
                    }
                }
                Some(ConstVal::Atom(AtomKey::Bool(true)))
            }
            (B::ColonGt, [k, v]) => {
                let vk = self.eval(k)?;
                let vv = self.eval(v)?;
                let mut map = BTreeMap::new();
                map.insert(vk, vv);
                Some(ConstVal::Fn(map))
            }
            (B::AtAt, [f, g]) => {
                let vf = self.eval(f)?;
                let vg = self.eval(g)?;
                let mf = self.as_fn_map(vf)?;
                let mg = self.as_fn_map(vg)?;
                if mf.len() + mg.len() > MAX_SET_CARD {
                    return None;
                }
                // Left-biased union: keys in `mf` take precedence over `mg`.
                let mut out = mf;
                for (kg, vg) in mg {
                    let mut dup = false;
                    for kf in out.keys() {
                        if self.vals_eq(kf, &kg)? {
                            dup = true;
                            break;
                        }
                    }
                    if !dup {
                        out.insert(kg, vg);
                    }
                }
                Some(ConstVal::Fn(out))
            }
            (B::Domain, [f]) => match self.eval(f)? {
                ConstVal::Fn(map) => Some(ConstVal::Set(map.into_keys().collect())),
                ConstVal::Seq(xs) => {
                    let dom = (1..=xs.len()).map(|i| ConstVal::Atom(AtomKey::Int(i as i128))).collect();
                    Some(ConstVal::Set(dom))
                }
                _ => None,
            },
            (B::Cup, [a, b]) => {
                let ConstVal::Set(mut sa) = self.eval(a)? else { return None };
                let ConstVal::Set(sb) = self.eval(b)? else { return None };
                for x in sb {
                    self.insert_checked(&mut sa, x)?;
                }
                Some(ConstVal::Set(sa))
            }
            (B::Cap, [a, b]) => {
                let ConstVal::Set(sa) = self.eval(a)? else { return None };
                let ConstVal::Set(sb) = self.eval(b)? else { return None };
                let mut out = BTreeSet::new();
                for x in sa {
                    for y in &sb {
                        if self.vals_eq(&x, y)? {
                            out.insert(x);
                            break;
                        }
                    }
                }
                Some(ConstVal::Set(out))
            }
            (B::SetMinus, [a, b]) => {
                let ConstVal::Set(sa) = self.eval(a)? else { return None };
                let ConstVal::Set(sb) = self.eval(b)? else { return None };
                let mut out = BTreeSet::new();
                for x in sa {
                    let mut in_b = false;
                    for y in &sb {
                        if self.vals_eq(&x, y)? {
                            in_b = true;
                            break;
                        }
                    }
                    if !in_b {
                        out.insert(x);
                    }
                }
                Some(ConstVal::Set(out))
            }
            (B::Union, [s]) => {
                let ConstVal::Set(outer) = self.eval(s)? else { return None };
                let mut out = BTreeSet::new();
                for inner in outer {
                    let ConstVal::Set(xs) = inner else { return None };
                    for x in xs {
                        self.insert_checked(&mut out, x)?;
                    }
                }
                Some(ConstVal::Set(out))
            }
            (B::Times, ds) if !ds.is_empty() => {
                let mut sets = Vec::with_capacity(ds.len());
                let mut card: usize = 1;
                for d in ds {
                    let ConstVal::Set(s) = self.eval(d)? else { return None };
                    card = card.checked_mul(s.len())?;
                    if card > MAX_SET_CARD {
                        return None;
                    }
                    sets.push(s);
                }
                let mut acc: Vec<Vec<ConstVal>> = vec![Vec::new()];
                for s in sets {
                    let mut next = Vec::with_capacity(acc.len() * s.len());
                    for prefix in &acc {
                        for x in &s {
                            let mut row = prefix.clone();
                            row.push(x.clone());
                            next.push(row);
                        }
                    }
                    acc = next;
                }
                Some(ConstVal::Set(acc.into_iter().map(ConstVal::Seq).collect()))
            }
            (B::DotDot, [lo, hi]) => {
                let a = self.eval_int(lo)?;
                let b = self.eval_int(hi)?;
                let len = (i64::from(b) - i64::from(a) + 1).max(0) as usize;
                if len > MAX_SET_CARD {
                    return None;
                }
                let set = (a..=b).map(|n| ConstVal::Atom(AtomKey::Int(i128::from(n)))).collect();
                Some(ConstVal::Set(set))
            }
            (B::Cardinality, [s]) => {
                let ConstVal::Set(set) = self.eval(s)? else { return None };
                Some(ConstVal::Atom(AtomKey::Int(set.len() as i128)))
            }
            (B::Len, [s]) => {
                let ConstVal::Seq(xs) = self.eval(s)? else { return None };
                Some(ConstVal::Atom(AtomKey::Int(xs.len() as i128)))
            }
            (B::Head, [s]) => {
                let ConstVal::Seq(xs) = self.eval(s)? else { return None };
                xs.first().cloned()
            }
            (B::Tail, [s]) => {
                let ConstVal::Seq(xs) = self.eval(s)? else { return None };
                if xs.is_empty() {
                    return None;
                }
                Some(ConstVal::Seq(xs[1..].to_vec()))
            }
            (B::Append, [s, elem]) => {
                let ConstVal::Seq(mut xs) = self.eval(s)? else { return None };
                xs.push(self.eval(elem)?);
                Some(ConstVal::Seq(xs))
            }
            (B::Concat, [a, b]) => {
                let ConstVal::Seq(mut xa) = self.eval(a)? else { return None };
                let ConstVal::Seq(xb) = self.eval(b)? else { return None };
                xa.extend(xb);
                Some(ConstVal::Seq(xa))
            }
            (B::SubSeq, [s, lo, hi]) => {
                let ConstVal::Seq(xs) = self.eval(s)? else { return None };
                let a = self.eval_int(lo)?;
                let b = self.eval_int(hi)?;
                if a > b {
                    return Some(ConstVal::Seq(Vec::new()));
                }
                if a < 1 || (b as usize) > xs.len() {
                    return None;
                }
                Some(ConstVal::Seq(xs[(a as usize - 1)..(b as usize)].to_vec()))
            }
            (B::Lt | B::Le | B::Gt | B::Ge, [a, b]) => {
                let va = self.eval_int(a)?;
                let vb = self.eval_int(b)?;
                let res = match op {
                    B::Lt => va < vb,
                    B::Le => va <= vb,
                    B::Gt => va > vb,
                    B::Ge => va >= vb,
                    _ => unreachable!(),
                };
                Some(ConstVal::Atom(AtomKey::Bool(res)))
            }
            (B::Plus, [a, b]) => {
                let r = self.eval_int(a)?.checked_add(self.eval_int(b)?)?;
                Some(ConstVal::Atom(AtomKey::Int(i128::from(r))))
            }
            (B::Minus, [a, b]) => {
                let r = self.eval_int(a)?.checked_sub(self.eval_int(b)?)?;
                Some(ConstVal::Atom(AtomKey::Int(i128::from(r))))
            }
            (B::Mul, [a, b]) => {
                let r = self.eval_int(a)?.checked_mul(self.eval_int(b)?)?;
                Some(ConstVal::Atom(AtomKey::Int(i128::from(r))))
            }
            (B::Div, [a, b]) => {
                let va = self.eval_int(a)?;
                let vb = self.eval_int(b)?;
                if vb <= 0 {
                    return None;
                }
                Some(ConstVal::Atom(AtomKey::Int(i128::from(va.div_euclid(vb)))))
            }
            (B::Mod, [a, b]) => {
                let va = self.eval_int(a)?;
                let vb = self.eval_int(b)?;
                if vb <= 0 {
                    return None;
                }
                Some(ConstVal::Atom(AtomKey::Int(i128::from(va.rem_euclid(vb)))))
            }
            (B::Neg, [a]) => {
                let r = self.eval_int(a)?.checked_neg()?;
                Some(ConstVal::Atom(AtomKey::Int(i128::from(r))))
            }
            _ => None,
        }
    }

    fn key_mv_type(&self, g: usize, i: usize) -> Option<MvType> {
        let info = self.groups.get(g)?;
        match info.kind {
            SymGroupKind::Model => Some(MvType::of_name(info.keys.get(i)?)),
            SymGroupKind::Str | SymGroupKind::Int => None,
        }
    }

    fn vals_comparable(&self, a: &ConstVal, b: &ConstVal) -> bool {
        match (a, b) {
            (ConstVal::Atom(AtomKey::Int(_)), ConstVal::Atom(AtomKey::Int(_)))
            | (ConstVal::Atom(AtomKey::Bool(_)), ConstVal::Atom(AtomKey::Bool(_)))
            | (ConstVal::Atom(AtomKey::Decimal(_)), ConstVal::Atom(AtomKey::Decimal(_))) => true,
            (ConstVal::Atom(AtomKey::Str(_)), ConstVal::Atom(AtomKey::Str(_))) => true,
            (ConstVal::Atom(AtomKey::Str(_)), ConstVal::Key(g, _)) | (ConstVal::Key(g, _), ConstVal::Atom(AtomKey::Str(_))) => {
                self.groups.get(*g).is_some_and(|gi| gi.kind == SymGroupKind::Str)
            }
            (ConstVal::Key(g1, i1), ConstVal::Key(g2, i2)) => {
                match (self.groups.get(*g1).map(|g| g.kind), self.groups.get(*g2).map(|g| g.kind)) {
                    (Some(SymGroupKind::Int), Some(SymGroupKind::Int)) => g1 == g2,
                    (Some(SymGroupKind::Str), Some(SymGroupKind::Str)) => true,
                    (Some(SymGroupKind::Model), Some(SymGroupKind::Model)) => {
                        mv_types_comparable(self.key_mv_type(*g1, *i1), self.key_mv_type(*g2, *i2))
                    }
                    (Some(SymGroupKind::Model), Some(SymGroupKind::Str)) => self.key_mv_type(*g1, *i1) == Some(MvType::Untyped),
                    (Some(SymGroupKind::Str), Some(SymGroupKind::Model)) => self.key_mv_type(*g2, *i2) == Some(MvType::Untyped),
                    _ => false,
                }
            }
            (ConstVal::Atom(AtomKey::Model(m)), other) | (other, ConstVal::Atom(AtomKey::Model(m))) => {
                let mt = MvType::of_name(m);
                match other {
                    ConstVal::Atom(AtomKey::Model(m2)) => mv_types_comparable(Some(mt), Some(MvType::of_name(m2))),
                    ConstVal::Key(g, i) if self.groups.get(*g).is_some_and(|gi| gi.kind == SymGroupKind::Model) => {
                        mv_types_comparable(Some(mt), self.key_mv_type(*g, *i))
                    }
                    _ => mt == MvType::Untyped,
                }
            }
            (ConstVal::Key(g, i), _) | (_, ConstVal::Key(g, i)) if self.groups.get(*g).is_some_and(|gi| gi.kind == SymGroupKind::Model) => {
                self.key_mv_type(*g, *i) == Some(MvType::Untyped)
            }
            (ConstVal::Seq(xs), ConstVal::Seq(ys)) => xs.len() != ys.len() || xs.iter().zip(ys).all(|(x, y)| self.vals_comparable(x, y)),
            (ConstVal::Set(xs), ConstVal::Set(ys)) => xs.iter().all(|x| ys.iter().all(|y| self.vals_comparable(x, y))),
            (ConstVal::Fn(mx), ConstVal::Fn(my)) => {
                mx.keys().all(|kx| my.keys().all(|ky| self.vals_comparable(kx, ky)))
                    && mx.iter().all(|(kx, vx)| my.get(kx).is_none_or(|vy| self.vals_comparable(vx, vy)))
            }
            (ConstVal::Seq(xs), ConstVal::Fn(m)) | (ConstVal::Fn(m), ConstVal::Seq(xs)) => {
                let seq_dom: BTreeMap<ConstVal, &ConstVal> =
                    xs.iter().enumerate().map(|(i, x)| (ConstVal::Atom(AtomKey::Int((i + 1) as i128)), x)).collect();
                seq_dom.keys().all(|kx| m.keys().all(|ky| self.vals_comparable(kx, ky)))
                    && seq_dom.iter().all(|(kx, vx)| m.get(kx).is_none_or(|vy| self.vals_comparable(vx, vy)))
            }
            _ => false,
        }
    }

    fn vals_eq(&self, a: &ConstVal, b: &ConstVal) -> Option<bool> {
        if !self.vals_comparable(a, b) {
            return None;
        }
        match (a, b) {
            (ConstVal::Seq(xs), ConstVal::Fn(m)) | (ConstVal::Fn(m), ConstVal::Seq(xs)) => {
                if xs.len() != m.len() {
                    return Some(false);
                }
                for (i, x) in xs.iter().enumerate() {
                    let Some(v) = m.get(&ConstVal::Atom(AtomKey::Int((i + 1) as i128))) else {
                        return Some(false);
                    };
                    if !self.vals_eq(x, v)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (ConstVal::Seq(xs), ConstVal::Seq(ys)) => {
                if xs.len() != ys.len() {
                    return Some(false);
                }
                for (x, y) in xs.iter().zip(ys) {
                    if !self.vals_eq(x, y)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (ConstVal::Set(xs), ConstVal::Set(ys)) => {
                if xs.len() != ys.len() {
                    return Some(false);
                }
                for x in xs {
                    let mut found = false;
                    for y in ys {
                        if self.vals_eq(x, y)? {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (ConstVal::Fn(mx), ConstVal::Fn(my)) => {
                if mx.len() != my.len() {
                    return Some(false);
                }
                for (kx, vx) in mx {
                    let mut found = false;
                    for (ky, vy) in my {
                        if self.vals_eq(kx, ky)? {
                            if !self.vals_eq(vx, vy)? {
                                return Some(false);
                            }
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return Some(false);
                    }
                }
                Some(true)
            }
            _ => Some(a == b),
        }
    }
}

fn mv_types_comparable(a: Option<MvType>, b: Option<MvType>) -> bool {
    match (a, b) {
        (Some(MvType::Untyped), _) | (_, Some(MvType::Untyped)) => true,
        (Some(MvType::Typed(c1)), Some(MvType::Typed(c2))) => c1 == c2,
        _ => false,
    }
}

/// Convert a finite [`ConstVal`] into a sound `sym_totality::Shape`, preserving
/// `exact_dom = true` on finite functions whenever the evaluated domain covers
/// every inhabitant of its inferred domain shape.
pub(in crate::optimize::phase) fn const_val_to_shape(val: &ConstVal, groups: &[GroupInfo]) -> Option<Shape> {
    use crate::optimize::phase::sym_totality::join_shape_pub;
    match val {
        ConstVal::Atom(AtomKey::Int(n)) => {
            let k = i32::try_from(*n).ok()?;
            Some(Shape::Int(Some((k, k))))
        }
        ConstVal::Atom(AtomKey::Bool(_)) => Some(Shape::Bool),
        ConstVal::Atom(AtomKey::Str(s)) => Some(Shape::str_unmoved(BTreeSet::from([s.clone()]))),
        ConstVal::Atom(AtomKey::Model(m)) => {
            Some(Shape::Model { groups: 0, mv_type: MvType::of_name(m), unmoved: Some(BTreeSet::from([m.clone()])) })
        }
        ConstVal::Atom(AtomKey::Decimal(_)) => None,
        ConstVal::Key(gi, _) => {
            let g = groups.get(*gi)?;
            match g.kind {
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
                    Some(Shape::Model { groups: 1u16 << *gi, mv_type: mv_type.unwrap_or(MvType::Unknown), unmoved: Some(BTreeSet::new()) })
                }
                SymGroupKind::Str => Some(Shape::Str { groups: 1u16 << *gi, unmoved: Some(BTreeSet::new()) }),
                SymGroupKind::Int => Some(Shape::IntKey { groups: 1u16 << *gi }),
            }
        }
        ConstVal::Seq(xs) => {
            let elems: Vec<Shape> = xs.iter().map(|x| const_val_to_shape(x, groups)).collect::<Option<_>>()?;
            Some(Shape::Tuple(elems))
        }
        ConstVal::Set(xs) => {
            let mut elem = Shape::Bottom;
            for x in xs {
                let s = const_val_to_shape(x, groups)?;
                elem = join_shape_pub(&elem, &s);
            }
            Some(Shape::Set { elem: Box::new(elem), finite: true, max_card: Some(xs.len() as u32) })
        }
        ConstVal::Fn(map) => {
            let mut dom = Shape::Bottom;
            let mut range = Shape::Bottom;
            for (k, v) in map {
                let ks = const_val_to_shape(k, groups)?;
                let vs = const_val_to_shape(v, groups)?;
                dom = join_shape_pub(&dom, &ks);
                range = join_shape_pub(&range, &vs);
            }
            let exact_dom = exact_shape_cardinality(&dom, groups).is_some_and(|card| card == map.len());
            Some(Shape::Func { dom: Box::new(dom), exact_dom, range: Box::new(range), max_dom: Some(map.len() as u32) })
        }
    }
}

fn exact_shape_cardinality(sh: &Shape, groups: &[GroupInfo]) -> Option<usize> {
    match sh {
        Shape::Bottom => Some(0),
        Shape::Bool => Some(2),
        Shape::Int(Some((lo, hi))) => usize::try_from(i64::from(*hi) - i64::from(*lo) + 1).ok(),
        Shape::IntKey { groups: mask } => {
            let mut total = 0usize;
            for (gi, g) in groups.iter().enumerate() {
                if (*mask & (1u16 << gi)) != 0 {
                    total = total.checked_add(g.int_keys.len())?;
                }
            }
            Some(total)
        }
        Shape::Model { groups: mask, unmoved: Some(unm), .. } | Shape::Str { groups: mask, unmoved: Some(unm) } => {
            let mut total = unm.len();
            for (gi, g) in groups.iter().enumerate() {
                if (*mask & (1u16 << gi)) != 0 {
                    total = total.checked_add(g.keys.len())?;
                }
            }
            Some(total)
        }
        Shape::Tuple(ts) => {
            let mut prod = 1usize;
            for t in ts {
                prod = prod.checked_mul(exact_shape_cardinality(t, groups)?)?;
            }
            Some(prod)
        }
        _ => None,
    }
}
