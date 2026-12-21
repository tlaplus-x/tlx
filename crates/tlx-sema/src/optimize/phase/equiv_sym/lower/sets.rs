//! Constant-set, `.cfg` value, stratified `k`-subset, set/bag builtin lowering,
//! and atom-sort classification for `equiv_sym`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use super::{AtomKey, AtomKind, GroupMask, LowerCtx};
use crate::optimize::phase::sym_norm::{classify_ac_op, AcOpKind};
use crate::optimize::phase::SymGroupKind;
use crate::{builtins::Builtin as B, hir::*};

/// One exact set of `k`-subsets of a single symmetric group, together with the
/// key-free fixed atoms every member shares (`try_symmetric_k_subsets`).
#[derive(Default)]
struct KSubsetStratum {
    group: Option<usize>,
    moved: BTreeSet<BTreeSet<Arc<str>>>,
}

impl LowerCtx<'_> {
    pub(super) fn lower_set_enum(&mut self, e: &Expr, es: &[Expr], allow_prime: bool, in_prime: bool) -> Option<String> {
        if let Some(cfg_set) = self.try_const_set_enum(es) {
            if self.try_group_set(&cfg_set).is_some_and(|(mask, _)| mask != 0) {
                return self.lower_cfg_value(&cfg_set);
            }
            if let CfgValue::Set(elems) = &cfg_set {
                if let Some(ksub) = self.try_symmetric_k_subsets(elems) {
                    return Some(ksub);
                }
            }
        }
        if self.subgroup_generators.is_some() && self.int_groups_mask() != 0 {
            if let Some(s) = self.try_lower_subgroup_const(e, true) {
                return Some(s);
            }
        }
        let items: Vec<_> = es.iter().map(|x| self.lower_expr_rec(x, allow_prime, in_prime)).collect::<Option<_>>()?;
        Some(format!("(Expr.setEnum [{}])", items.join(", ")))
    }

    pub(super) fn lower_set_builtin(&mut self, op: B, args: &[Expr], allow_prime: bool, in_prime: bool) -> Option<String> {
        match (op, args) {
            (B::Cup, [a, b]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                Some(format!("(Expr.cup {ea} {eb})"))
            }
            (B::Cap, [a, b]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                Some(format!("(Expr.cap {ea} {eb})"))
            }
            (B::SetMinus, [a, b]) => {
                let ea = self.lower_expr_rec(a, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                Some(format!("(Expr.setMinus {ea} {eb})"))
            }
            (B::Union, [s]) => {
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                Some(format!("(Expr.union {es})"))
            }
            (B::Subset, [s]) => {
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                Some(format!("(Expr.powerset {es})"))
            }
            (B::KSubset, [k, s]) => {
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                let ek = self.with_temp_local(|ctx| ctx.lower_expr_rec(k, allow_prime, in_prime))?;
                Some(format!("(Expr.setFilter (Expr.powerset {es}) (Form.eq (Expr.card (Expr.localVar 0)) {ek}))"))
            }
            (B::Times, ds) if !ds.is_empty() => {
                let items: Vec<_> = ds.iter().map(|d| self.lower_expr_rec(d, allow_prime, in_prime)).collect::<Option<_>>()?;
                Some(format!("(Expr.cartesian [{}])", items.join(", ")))
            }
            (B::Cardinality, [s]) => {
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                Some(format!("(Expr.card {es})"))
            }
            _ => None,
        }
    }

    pub(super) fn lower_bag_builtin(&mut self, op: B, args: &[Expr], allow_prime: bool, in_prime: bool) -> Option<String> {
        match (op, args) {
            (B::EmptyBag, []) => Some("(Expr.recLit [])".to_string()),
            (B::SetToBag, [s]) => {
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                let one = self.int_expr(1);
                Some(format!("(Expr.fnConstruct {es} {one})"))
            }
            (B::BagToSet, [b]) => {
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                Some(format!("(Expr.domain {eb})"))
            }
            (B::CopiesIn, [elem, b]) => {
                let ee = self.lower_expr_rec(elem, allow_prime, in_prime)?;
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                Some(format!("(Expr.copiesIn {ee} {eb})"))
            }
            (B::BagCup, [b1, b2]) => {
                let e1 = self.lower_expr_rec(b1, allow_prime, in_prime)?;
                let e2 = self.lower_expr_rec(b2, allow_prime, in_prime)?;
                Some(format!("(Expr.bagCup {e1} {e2})"))
            }
            (B::BagDiff, [b1, b2]) => {
                let e1 = self.lower_expr_rec(b1, allow_prime, in_prime)?;
                let e2 = self.lower_expr_rec(b2, allow_prime, in_prime)?;
                Some(format!("(Expr.bagDiff {e1} {e2})"))
            }
            (B::BagUnion, [s]) => {
                let es = self.lower_expr_rec(s, allow_prime, in_prime)?;
                Some(format!("(Expr.bagUnion {es})"))
            }
            (B::BagCardinality, [b]) => {
                let eb = self.lower_expr_rec(b, allow_prime, in_prime)?;
                Some(format!("(Expr.bagCard {eb})"))
            }
            (B::BagOfAll, [f_lam, bag]) => {
                let ExprKind::Lambda { params, body } = &*f_lam.kind else { return None };
                let [p] = params.as_slice() else { return None };
                let eb = self.lower_expr_rec(bag, allow_prime, in_prime)?;
                let dom_shape = self.totality.bag_dom_shape(bag, in_prime, &self.check_env);
                let ef = self.with_local_slot(*p, AtomKind::Unknown, dom_shape, Some((bag.clone(), in_prime)), |ctx| {
                    ctx.lower_expr_rec(body, allow_prime, in_prime)
                })?;
                self.charge(format!("(Expr.bagOfAll {eb} {ef})"))
            }
            (B::FoldBag, [op_lam, base, bag]) => {
                let ac = classify_ac_op(op_lam)?;
                let eb = self.lower_expr_rec(bag, allow_prime, in_prime)?;
                let ebase = self.lower_expr_rec(base, allow_prime, in_prime)?;
                self.charge(format!("(Expr.foldBag {} {eb} {ebase})", ac.lean_ctor()))
            }
            _ => None,
        }
    }

    fn try_const_cfg_value(&self, e: &Expr, depth: usize) -> Option<CfgValue> {
        if depth == 0 {
            return None;
        }
        match &*e.kind {
            ExprKind::Bool(b) => Some(CfgValue::Bool(*b)),
            ExprKind::Num(n) => i64::try_from(*n).ok().map(CfgValue::Int),
            ExprKind::Str(s) => Some(CfgValue::Str(s.to_string())),
            ExprKind::Const(cid) => Some((*self.consts.get(cid)?).clone()),
            ExprKind::CfgLiteral(v) => Some((**v).clone()),
            ExprKind::Tuple(es) => es.iter().map(|x| self.try_const_cfg_value(x, depth - 1)).collect::<Option<_>>().map(CfgValue::Tuple),
            ExprKind::SetEnum(es) => es.iter().map(|x| self.try_const_cfg_value(x, depth - 1)).collect::<Option<_>>().map(CfgValue::Set),
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => self.try_const_cfg_value(&args[0], depth - 1),
            _ => None,
        }
    }

    pub(super) fn try_const_set_enum(&self, es: &[Expr]) -> Option<CfgValue> {
        let mut vals = Vec::with_capacity(es.len());
        for e in es {
            vals.push(self.try_const_cfg_value(e, 32)?);
        }
        Some(CfgValue::Set(vals))
    }

    pub(super) fn try_group_set<'b>(&self, val: &'b CfgValue) -> Option<(GroupMask, Vec<&'b CfgValue>)> {
        let CfgValue::Set(elems) = val else { return None };
        // Exact sort-separated Int scalarset group set (e.g. `KEY = {1, 2}`).
        if self.int_groups_mask() != 0 && !elems.is_empty() {
            if let Some(ints) = elems
                .iter()
                .map(|e| match e {
                    CfgValue::Int(n) => i32::try_from(*n).ok(),
                    _ => None,
                })
                .collect::<Option<BTreeSet<i32>>>()
            {
                for (gi, g) in self.groups.iter().enumerate() {
                    if g.kind == SymGroupKind::Int && g.int_key_set == ints {
                        return Some((1 << gi, Vec::new()));
                    }
                }
            }
        }
        let mut model_names: BTreeSet<&str> = BTreeSet::new();
        let mut str_names: BTreeSet<&str> = BTreeSet::new();
        let mut fixed = Vec::new();
        for elem in elems {
            match elem {
                CfgValue::ModelValue(m) if self.all_keys.contains_model(m.as_str()) => {
                    model_names.insert(m.as_str());
                }
                CfgValue::Str(s) if self.all_keys.contains_str(s.as_str()) => {
                    str_names.insert(s.as_str());
                }
                _ => fixed.push(elem),
            }
        }
        let mut mask: GroupMask = 0;
        for (gi, g) in self.groups.iter().enumerate() {
            let names = match g.kind {
                SymGroupKind::Model => &model_names,
                SymGroupKind::Str => &str_names,
                SymGroupKind::Int => continue,
            };
            let count = g.key_set.iter().filter(|k| names.contains(k.as_ref())).count();
            if count == g.key_set.len() {
                mask |= 1 << gi;
            } else if count > 0 {
                return None;
            }
        }
        Some((mask, fixed))
    }

    /// A `.cfg` value that is one key-free atom, for the fixed part of a
    /// stratified `k`-subset family. Symmetric moved keys (both `Model` and `Str`)
    /// belong on the moved side and are never fixed here.
    fn fixed_atom_key(&self, v: &CfgValue) -> Option<AtomKey> {
        match v {
            CfgValue::Int(n) => Some(AtomKey::Int(i128::from(*n))),
            CfgValue::Str(s) if !self.all_keys.contains_str(s.as_str()) => Some(AtomKey::Str(Arc::from(s.as_str()))),
            CfgValue::Bool(b) => Some(AtomKey::Bool(*b)),
            CfgValue::ModelValue(m) if !self.all_keys.contains_model(m.as_str()) => Some(AtomKey::Model(Arc::from(m.as_str()))),
            _ => None,
        }
    }

    /// Recognize a set of `k`-subsets of one group per fixed-atom stratum, e.g.
    /// `Quorum = {{a1, a2}, {a1, a3}, {a2, a3}}` or the mixed
    /// `{{a1, a2, fa1}, {a1, a3, fa1}, {a2, a3, fa1}, {a1, a2, a3}}` in which
    /// `fa1` is a key-free atom outside every group. Each inner set is split
    /// into the moved keys of one group and its key-free fixed atoms; all inner
    /// sets sharing a fixed-atom stratum must together be the exact union of
    /// the `|G_g|`-choose-`k` subsets of that group for the sizes `k` present.
    /// A stratum lowers to `{Q \cup F : Q \in SUBSET Group_g, Cardinality(Q) \in
    /// sizes}` and the strata combine with `\cup`, so no new certificate
    /// definition is needed.
    pub(super) fn try_symmetric_k_subsets(&mut self, elems: &[CfgValue]) -> Option<String> {
        if elems.is_empty() {
            return None;
        }
        let mut strata: BTreeMap<BTreeSet<AtomKey>, KSubsetStratum> = BTreeMap::new();
        for elem in elems {
            let CfgValue::Set(sub) = elem else { return None };
            let mut fixed: BTreeSet<AtomKey> = BTreeSet::new();
            let mut moved: BTreeSet<Arc<str>> = BTreeSet::new();
            let mut group: Option<usize> = None;
            for item in sub {
                match item {
                    CfgValue::ModelValue(m) if self.all_keys.contains_model(m.as_str()) => {
                        let gi = self.groups.iter().position(|g| g.kind == SymGroupKind::Model && g.key_set.contains(m.as_str()))?;
                        if group.is_some_and(|prev| prev != gi) {
                            return None;
                        }
                        group = Some(gi);
                        moved.insert(Arc::from(m.as_str()));
                    }
                    CfgValue::Str(s) if self.all_keys.contains_str(s.as_str()) => {
                        let gi = self.groups.iter().position(|g| g.kind == SymGroupKind::Str && g.key_set.contains(s.as_str()))?;
                        if group.is_some_and(|prev| prev != gi) {
                            return None;
                        }
                        group = Some(gi);
                        moved.insert(Arc::from(s.as_str()));
                    }
                    other => {
                        fixed.insert(self.fixed_atom_key(other)?);
                    }
                }
            }
            let stratum = strata.entry(fixed).or_default();
            // No moved key: covered by the `k = 0` family of whichever group the
            // stratum's other members use.
            if let Some(gi) = group {
                if stratum.group.is_some_and(|prev| prev != gi) {
                    return None;
                }
                stratum.group = Some(gi);
            }
            stratum.moved.insert(moved);
        }
        if strata.values().all(|s| s.group.is_none()) {
            return None;
        }
        // Every stratum must be exactly the union of its group's `k`-subsets.
        for stratum in strata.values() {
            let Some(gi) = stratum.group else { continue };
            let n = self.groups[gi].keys.len();
            let sizes: BTreeSet<usize> = stratum.moved.iter().map(BTreeSet::len).collect();
            let mut expected = 0usize;
            for bits in 0usize..(1usize << n) {
                if !sizes.contains(&(bits.count_ones() as usize)) {
                    continue;
                }
                expected += 1;
                let sub: BTreeSet<Arc<str>> = (0..n).filter(|&i| (bits & (1 << i)) != 0).map(|i| self.groups[gi].keys[i].clone()).collect();
                if !stratum.moved.contains(&sub) {
                    return None;
                }
            }
            if stratum.moved.len() != expected {
                return None;
            }
        }
        let mut parts: Vec<String> = Vec::with_capacity(strata.len());
        for (fixed, stratum) in &strata {
            let fixed_exprs: Vec<String> = fixed
                .iter()
                .map(|k| {
                    let id = self.atom_id_of(k.clone());
                    format!("(Expr.atom {id})")
                })
                .collect();
            let Some(gi) = stratum.group else {
                // A stratum of one fixed-only set: `{{F}}`, with no group read.
                parts.push(format!("(Expr.setEnum [(Expr.setEnum [{}])])", fixed_exprs.join(", ")));
                continue;
            };
            self.used_groups |= 1 << gi;
            let m = self.mask_lean(1 << gi);
            let sizes: BTreeSet<usize> = stratum.moved.iter().map(BTreeSet::len).collect();
            let size_exprs: Vec<String> = sizes.iter().map(|&k| self.int_expr(k as i128)).collect();
            let filtered = format!(
                "(Expr.setFilter (Expr.powerset (Expr.groupSet {m})) (Form.mem (Expr.card (Expr.localVar 0)) (SetPred.enum [{}])))",
                size_exprs.join(", ")
            );
            if fixed.is_empty() {
                parts.push(filtered);
            } else {
                parts.push(format!("(Expr.setMap {filtered} (Expr.cup (Expr.localVar 0) (Expr.setEnum [{}])))", fixed_exprs.join(", ")));
            }
        }
        let mut combined = parts.pop()?;
        while let Some(part) = parts.pop() {
            combined = format!("(Expr.cup {part} {combined})");
        }
        Some(combined)
    }

    pub(super) fn lower_cfg_value(&mut self, val: &CfgValue) -> Option<String> {
        self.bump()?;
        match val {
            CfgValue::Int(n) => Some(self.int_expr(i128::from(*n))),
            CfgValue::Str(s) => {
                if self.all_keys.contains_str(s.as_str()) {
                    return None;
                }
                let id = self.atom_id(AtomKey::Str(Arc::from(s.as_str())));
                Some(format!("(Expr.atom {id})"))
            }
            CfgValue::Bool(b) => {
                let id = self.atom_id(AtomKey::Bool(*b));
                Some(format!("(Expr.atom {id})"))
            }
            CfgValue::ModelValue(m) => {
                if self.all_keys.contains_model(m.as_str()) {
                    return None;
                }
                let id = self.atom_id(AtomKey::Model(Arc::from(m.as_str())));
                Some(format!("(Expr.atom {id})"))
            }
            CfgValue::Tuple(es) => {
                let items: Vec<_> = es.iter().map(|e| self.lower_cfg_value(e)).collect::<Option<_>>()?;
                Some(format!("(Expr.seqLit [{}])", items.join(", ")))
            }
            CfgValue::Set(elems) => {
                if let Some((mask, fixed)) = self.try_group_set(val) {
                    if mask != 0 {
                        self.used_groups |= mask;
                        let g = format!("(Expr.groupSet {})", self.mask_lean(mask));
                        if fixed.is_empty() {
                            return Some(g);
                        }
                        let fixed_exprs: Vec<_> = fixed.iter().map(|e| self.lower_cfg_value(e)).collect::<Option<_>>()?;
                        return Some(format!("(Expr.cup {g} (Expr.setEnum [{}]))", fixed_exprs.join(", ")));
                    }
                }
                if let Some(ksub) = self.try_symmetric_k_subsets(elems) {
                    return Some(ksub);
                }
                let items: Vec<_> = elems.iter().map(|e| self.lower_cfg_value(e)).collect::<Option<_>>()?;
                Some(format!("(Expr.setEnum [{}])", items.join(", ")))
            }
        }
    }

    /// Whether a `.cfg` value is one key-free atom: the same test `lower_cfg_value`
    /// applies when it lowers the value to `Expr.atom`.
    fn cfg_value_is_atom(&self, v: &CfgValue) -> bool {
        match v {
            CfgValue::Int(_) | CfgValue::Bool(_) => true,
            CfgValue::Str(s) => !self.all_keys.contains_str(s.as_str()),
            CfgValue::ModelValue(m) => !self.all_keys.contains_model(m.as_str()),
            _ => false,
        }
    }

    fn is_definitely_atom(&self, e: &Expr) -> bool {
        match &*e.kind {
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Decimal(_) => true,
            ExprKind::Str(s) => !self.all_keys.contains_str(s),
            ExprKind::CfgLiteral(v) => self.cfg_value_is_atom(v),
            ExprKind::Local(id) => self.local_atom_kind(*id) == AtomKind::Atom,
            ExprKind::Const(cid) => self.consts.get(cid).is_some_and(|v| self.cfg_value_is_atom(v)),
            ExprKind::Builtin { op, args } => match op {
                B::Cardinality
                | B::Len
                | B::Plus
                | B::Minus
                | B::Mul
                | B::Div
                | B::Mod
                | B::Pow
                | B::Neg
                | B::Gcd
                | B::Atoi
                | B::SetMax
                | B::SetMin
                | B::Not
                | B::Implies
                | B::Equiv
                | B::Eq
                | B::Neq
                | B::In
                | B::NotIn
                | B::SubsetEq
                | B::Lt
                | B::Le
                | B::Gt
                | B::Ge
                | B::IsFiniteSet
                | B::IsInjective
                | B::IsABag
                | B::BagIn
                | B::SqSubseteq
                | B::CopiesIn
                | B::BagCardinality => true,
                B::TLCEval => args.first().is_some_and(|a| self.is_definitely_atom(a)),
                B::FoldSet | B::FoldFunction | B::FoldFunctionOnSet | B::MapThenFoldSet | B::FoldBag => {
                    args.first().and_then(classify_ac_op).is_some_and(|ac| {
                        matches!(
                            ac,
                            AcOpKind::IntAdd
                                | AcOpKind::IntMul
                                | AcOpKind::IntMax
                                | AcOpKind::IntMin
                                | AcOpKind::BoolAnd
                                | AcOpKind::BoolOr
                        )
                    })
                }
                _ => false,
            },
            ExprKind::If { then, els, .. } => self.is_definitely_atom(then) && self.is_definitely_atom(els),
            ExprKind::And(_) | ExprKind::Or(_) | ExprKind::Quant { .. } => true,
            _ => false,
        }
    }

    pub(super) fn is_definitely_atom_set(&self, e: &Expr) -> bool {
        match &*e.kind {
            ExprKind::Local(id) => self.local_atom_kind(*id) == AtomKind::AtomSet,
            ExprKind::CfgLiteral(v) => match &**v {
                CfgValue::Set(es) => self.try_group_set(v).is_none_or(|(m, _)| m == 0) && es.iter().all(|v| self.cfg_value_is_atom(v)),
                _ => false,
            },
            ExprKind::SetEnum(es) => es.iter().all(|x| self.is_definitely_atom(x)),
            ExprKind::SetFilter { bound, .. } => self.is_definitely_atom_set(&bound.set),
            ExprKind::SetMap { expr, .. } => self.is_definitely_atom(expr),
            ExprKind::Const(cid) => match self.consts.get(cid) {
                Some(v @ CfgValue::Set(es)) => {
                    self.try_group_set(v).is_none_or(|(m, _)| m == 0) && es.iter().all(|v| self.cfg_value_is_atom(v))
                }
                _ => false,
            },
            ExprKind::Builtin { op, args } => match (op, args.as_slice()) {
                (B::DotDot, [_, _]) | (B::Boolean, []) => true,
                (B::Cup | B::Cap | B::SetMinus, [a, b]) => self.is_definitely_atom_set(a) && self.is_definitely_atom_set(b),
                (B::TLCEval, [a]) => self.is_definitely_atom_set(a),
                _ => false,
            },
            _ => false,
        }
    }
}
