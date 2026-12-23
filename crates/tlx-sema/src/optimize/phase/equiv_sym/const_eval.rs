//! Bounded closed-constant lifting, comparability validation, and Lean
//! rendering for `SubgroupSymCertificate`.
//!
//! Instead of duplicating a full TLA+ expression evaluator inside `tlx-sema`,
//! callers with access to `tlx-eval` supply a [`ConstOracle`] backed by
//! `Interp::eval` (`ARCH-01`, `ARCH-05`, `CODE-08`). When no oracle is passed
//! (pure `tlx-sema` unit/integration tests), a small literal/`.cfg`-only
//! fallback handles closed literal and `.cfg` values directly.
//!
//! Both paths normalize into bounded [`RawConst`] values and flow through one
//! shared scalarset key-mapping, `Int`-key lifting, and `sym_totality::Shape`
//! conversion pipeline.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use super::{AtomKey, GroupInfo, GroupMask, MovedKeys};
use crate::builtins::{Builtin as B, Effect};
use crate::hir::*;
use crate::optimize::phase::sym_totality::{MvType, Shape};
use crate::optimize::phase::SymGroupKind;

/// Maximum total value nodes allowed in a materialized closed constant.
pub const MAX_CONST_NODES: usize = 1024;
/// Maximum nesting depth allowed in a materialized closed constant.
pub const MAX_CONST_DEPTH: usize = 16;
/// Maximum cardinality of any set, sequence, record, or function in a closed constant.
pub const MAX_SET_CARD: usize = 256;

/// Normalized finite closed TLA+ constant value returned by a [`ConstOracle`]
/// before scalarset key mapping and `Int`-key lifting.
///
/// By contract, `1..n`-domain functions (including the empty function) are
/// represented as [`RawConst::Seq`] and non-empty string-domain functions as
/// [`RawConst::Record`], matching `tlx-value`'s canonical forms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawConst {
    Bool(bool),
    Int(i128),
    Str(Arc<str>),
    Model(Arc<str>),
    Seq(Vec<RawConst>),
    Set(Vec<RawConst>),
    Record(BTreeMap<Arc<str>, RawConst>),
    Fn(Vec<(RawConst, RawConst)>),
}

/// Bounded constant-expression evaluation oracle passed from `tlx-eval` into
/// `tlx-sema::optimize` so symmetry certification reuses `Interp::eval`.
pub trait ConstOracle {
    /// Evaluate a closed normalized HIR expression into a bounded [`RawConst`].
    /// Must fail closed (`None`) on open references, volatile/effectful
    /// operations, evaluation errors, or size/depth/cardinality caps.
    fn eval_closed(&self, expr: &Expr) -> Option<RawConst>;

    /// True iff `expr` is closed, pure, and evaluates at runtime to a fully
    /// materialized (non-lazy) value (`Value::is_normal()`), so set-membership
    /// checks cannot trigger lazy-set runtime errors. Defaults to `false`.
    fn is_materialized_closed(&self, _expr: &Expr) -> bool {
        false
    }
}

/// One structural navigation step along a TLA+ value path for position-typed
/// `Int` scalarset leaf collection (shared by `tlx-sema` and `tlx-eval`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PosStep<F = Arc<str>> {
    SeqIdx(usize),
    SetElem,
    FnDom,
    FnRange,
    RecField(F),
}

/// Shared position-path accumulator for collecting `i32` leaf values across
/// structured TLA+ values (`ConstVal` in `tlx-sema` and `Value` in `tlx-eval`).
#[derive(Clone, Debug)]
pub struct IntLeafCollector<F: Ord = Arc<str>> {
    path: Vec<PosStep<F>>,
    leaves: BTreeMap<Vec<PosStep<F>>, Vec<Option<i32>>>,
}

impl<F: Ord> Default for IntLeafCollector<F> {
    fn default() -> Self {
        Self::new()
    }
}

impl<F: Ord> IntLeafCollector<F> {
    pub fn new() -> Self {
        Self { path: Vec::new(), leaves: BTreeMap::new() }
    }

    pub fn into_leaves(self) -> BTreeMap<Vec<PosStep<F>>, Vec<Option<i32>>> {
        self.leaves
    }
}

impl<F: Clone + Ord> IntLeafCollector<F> {
    pub fn record_int(&mut self, n: Option<i32>) {
        self.leaves.entry(self.path.clone()).or_default().push(n);
    }

    pub fn record_non_int(&mut self) {
        self.leaves.entry(self.path.clone()).or_default().push(None);
    }

    pub fn with_step(&mut self, step: PosStep<F>, f: impl FnOnce(&mut Self)) {
        self.path.push(step);
        f(self);
        self.path.pop();
    }

    pub fn visit_seq<'a, T: 'a>(&mut self, items: impl IntoIterator<Item = &'a T>, mut visit: impl FnMut(&'a T, &mut Self)) {
        for (i, item) in items.into_iter().enumerate() {
            self.with_step(PosStep::SeqIdx(i), |c| visit(item, c));
        }
    }

    pub fn visit_set<'a, T: 'a>(&mut self, items: impl IntoIterator<Item = &'a T>, mut visit: impl FnMut(&'a T, &mut Self)) {
        self.with_step(PosStep::SetElem, |c| {
            for item in items {
                visit(item, c);
            }
        });
    }

    pub fn visit_record<'a, T: 'a>(&mut self, fields: impl IntoIterator<Item = (F, &'a T)>, mut visit: impl FnMut(&'a T, &mut Self)) {
        for (field, val) in fields {
            self.with_step(PosStep::RecField(field), |c| visit(val, c));
        }
    }

    pub fn visit_fn<'a, K: 'a, V: 'a>(
        &mut self,
        keys: impl IntoIterator<Item = &'a K>,
        vals: impl IntoIterator<Item = &'a V>,
        mut visit_k: impl FnMut(&'a K, &mut Self),
        mut visit_v: impl FnMut(&'a V, &mut Self),
    ) {
        self.with_step(PosStep::FnDom, |c| {
            for k in keys {
                visit_k(k, c);
            }
        });
        self.with_step(PosStep::FnRange, |c| {
            for v in vals {
                visit_v(v, c);
            }
        });
    }
}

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

/// True iff `e` is a closed, pure, non-volatile normalized HIR expression with
/// no state variables, no primed/action/temporal constructs, no unexpanded
/// `Apply`/`Let`/`OpArg`, and no free locals or free `@`.
pub fn is_closed_expr(e: &Expr) -> bool {
    let mut bound = Vec::new();
    is_closed_rec(e, &mut bound, false)
}

fn is_closed_rec(e: &Expr, bound: &mut Vec<LocalId>, allow_at: bool) -> bool {
    match &*e.kind {
        ExprKind::Num(_)
        | ExprKind::BigNum(_)
        | ExprKind::Decimal(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Const(_)
        | ExprKind::CfgLiteral(_) => true,
        ExprKind::Var(_)
        | ExprKind::InstVar { .. }
        | ExprKind::Apply { .. }
        | ExprKind::OpArg(_)
        | ExprKind::QuantUnbounded { .. }
        | ExprKind::TemporalQuant { .. }
        | ExprKind::Let { .. }
        | ExprKind::BoxAction { .. }
        | ExprKind::AngleAction { .. }
        | ExprKind::Fairness { .. } => false,
        ExprKind::Local(l) => bound.contains(l),
        ExprKind::At => allow_at,
        ExprKind::Lambda { params, body } => {
            let mark = bound.len();
            bound.extend(params.iter().copied());
            let ok = is_closed_rec(body, bound, allow_at);
            bound.truncate(mark);
            ok
        }
        ExprKind::Choose { vars, set, body } => {
            let Some(set) = set else { return false };
            if !is_closed_rec(set, bound, allow_at) {
                return false;
            }
            let mark = bound.len();
            bound.extend(vars.locals());
            let ok = is_closed_rec(body, bound, allow_at);
            bound.truncate(mark);
            ok
        }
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
        ExprKind::SetMap { expr, bounds } | ExprKind::FnConstruct { bounds, body: expr } | ExprKind::Quant { bounds, body: expr, .. } => {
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
        ExprKind::Builtin { op, args } => {
            if op.metadata().effect != Effect::Pure
                || op.is_volatile()
                || matches!(
                    op,
                    B::Prime
                        | B::Unchanged
                        | B::Enabled
                        | B::Always
                        | B::Eventually
                        | B::LeadsTo
                        | B::Compose
                        | B::Assert
                        | B::AssertError
                        | B::IOEnv
                        | B::TLCCache
                )
            {
                return false;
            }
            args.iter().all(|a| is_closed_rec(a, bound, allow_at))
        }
    }
}

/// Return `true` iff `val` is fixed by every subgroup generator when subgroup
/// generators are supplied, or is completely key-free (`used_groups() == 0`)
/// in full-product mode (trivially fixed by all full-group permutations).
pub(in crate::optimize::phase) fn const_val_fixed_by_generators(val: &ConstVal, subgroup_generators: Option<&[Vec<Vec<usize>>]>) -> bool {
    match subgroup_generators {
        Some(gens) => gens.iter().all(|g| val.fixed_by(g)),
        None => val.used_groups() == 0,
    }
}

/// Evaluate a closed normalized HIR expression into a bounded [`ConstVal`],
/// lifting orbit-complete `SymGroupKind::Int` leaf positions when applicable,
/// and verify stabilization under `subgroup_generators` (or key-freeness in
/// full-product mode). Shared by `sym_totality` (`infer`, `check`) and
/// `equiv_sym::lower` (`CODE-08`).
pub(in crate::optimize::phase) fn eval_stabilized_closed_const<'a, 'c>(
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    resolve_const: &dyn Fn(ConstId) -> Option<&'c CfgValue>,
    oracle: Option<&dyn ConstOracle>,
    subgroup_generators: Option<&[Vec<Vec<usize>>]>,
    e: &Expr,
) -> Option<ConstVal> {
    let val = eval_closed_const_lifted(groups, all_keys, resolve_const, oracle, subgroup_generators, e)?;
    const_val_fixed_by_generators(&val, subgroup_generators).then_some(val)
}

/// Evaluate a closed normalized HIR expression into a bounded [`ConstVal`],
/// optionally lifting orbit-complete `SymGroupKind::Int` scalarset leaf positions
/// to `ConstVal::Key(g, idx)` whenever `subgroup_generators` is supplied and the
/// lifted value is stabilized by every generator.
pub(in crate::optimize::phase) fn eval_closed_const_lifted<'a, 'c>(
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    resolve_const: &dyn Fn(ConstId) -> Option<&'c CfgValue>,
    oracle: Option<&dyn ConstOracle>,
    subgroup_generators: Option<&[Vec<Vec<usize>>]>,
    e: &Expr,
) -> Option<ConstVal> {
    let val = eval_closed_const(groups, all_keys, resolve_const, oracle, e)?;
    let Some(gens) = subgroup_generators else {
        return Some(val);
    };
    if !groups.iter().any(|g| g.kind == SymGroupKind::Int) {
        return Some(val);
    }
    Some(lift_int_keys_for_generators(val, groups, gens))
}

/// Evaluate a closed normalized HIR expression into a bounded [`ConstVal`],
/// delegating to `oracle` when provided or falling back to closed literal/`.cfg`
/// evaluation for oracle-less `tlx-sema` tests.
pub(in crate::optimize::phase) fn eval_closed_const<'a, 'c>(
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    resolve_const: &dyn Fn(ConstId) -> Option<&'c CfgValue>,
    oracle: Option<&dyn ConstOracle>,
    e: &Expr,
) -> Option<ConstVal> {
    if !is_closed_expr(e) {
        return None;
    }
    let raw = match oracle {
        Some(o) => o.eval_closed(e)?,
        None => {
            let mut nodes = 0usize;
            eval_literal_fallback(resolve_const, e, 0, &mut nodes)?
        }
    };
    let mut nodes = 0usize;
    let val = raw_to_const_val(&raw, groups, all_keys, 0, &mut nodes)?;
    if val.node_count() > MAX_CONST_NODES || val.depth() > MAX_CONST_DEPTH {
        return None;
    }
    Some(val)
}

fn charge_node(nodes: &mut usize) -> Option<()> {
    *nodes = nodes.checked_add(1)?;
    (*nodes <= MAX_CONST_NODES).then_some(())
}

/// Small literal/`.cfg`-only fallback used when no `ConstOracle` is supplied
/// (pure `tlx-sema` unit/integration tests that do not link `tlx-eval`).
fn eval_literal_fallback<'c>(
    resolve_const: &dyn Fn(ConstId) -> Option<&'c CfgValue>,
    e: &Expr,
    depth: usize,
    nodes: &mut usize,
) -> Option<RawConst> {
    if depth > MAX_CONST_DEPTH {
        return None;
    }
    match &*e.kind {
        ExprKind::Bool(b) => {
            charge_node(nodes)?;
            Some(RawConst::Bool(*b))
        }
        ExprKind::Num(n) => {
            charge_node(nodes)?;
            i32::try_from(*n).ok()?;
            Some(RawConst::Int(*n))
        }
        ExprKind::Str(s) => {
            charge_node(nodes)?;
            Some(RawConst::Str(s.clone()))
        }
        ExprKind::Const(cid) => cfg_to_raw_const(resolve_const(*cid)?, depth, nodes),
        ExprKind::CfgLiteral(v) => cfg_to_raw_const(v, depth, nodes),
        ExprKind::Tuple(es) => {
            if depth >= MAX_CONST_DEPTH || es.len() > MAX_SET_CARD {
                return None;
            }
            charge_node(nodes)?;
            let xs = es.iter().map(|x| eval_literal_fallback(resolve_const, x, depth + 1, nodes)).collect::<Option<_>>()?;
            Some(RawConst::Seq(xs))
        }
        ExprKind::SetEnum(es) => {
            if depth >= MAX_CONST_DEPTH || es.len() > MAX_SET_CARD {
                return None;
            }
            charge_node(nodes)?;
            let xs = es.iter().map(|x| eval_literal_fallback(resolve_const, x, depth + 1, nodes)).collect::<Option<_>>()?;
            Some(RawConst::Set(xs))
        }
        ExprKind::Record(fields) => {
            if depth >= MAX_CONST_DEPTH || fields.len() > MAX_SET_CARD {
                return None;
            }
            charge_node(nodes)?;
            if fields.is_empty() {
                return Some(RawConst::Seq(Vec::new()));
            }
            let mut map = BTreeMap::new();
            for (name, val) in fields {
                let rv = eval_literal_fallback(resolve_const, val, depth + 1, nodes)?;
                map.insert(name.clone(), rv);
            }
            Some(RawConst::Record(map))
        }
        ExprKind::Builtin { op, args } => eval_builtin_literal_fallback(resolve_const, *op, args, depth, nodes),
        _ => None,
    }
}

fn eval_builtin_literal_fallback<'c>(
    resolve_const: &dyn Fn(ConstId) -> Option<&'c CfgValue>,
    op: B,
    args: &[Expr],
    depth: usize,
    nodes: &mut usize,
) -> Option<RawConst> {
    if depth >= MAX_CONST_DEPTH {
        return None;
    }
    match (op, args) {
        (B::TLCEval, [a]) => {
            charge_node(nodes)?;
            eval_literal_fallback(resolve_const, a, depth + 1, nodes)
        }
        (B::Neg, [a]) => {
            charge_node(nodes)?;
            let RawConst::Int(n) = eval_literal_fallback(resolve_const, a, depth + 1, nodes)? else {
                return None;
            };
            let v = i32::try_from(n).ok()?.checked_neg()?;
            Some(RawConst::Int(i128::from(v)))
        }
        (B::Plus | B::Minus | B::Mul, [a, b]) => {
            charge_node(nodes)?;
            let RawConst::Int(na) = eval_literal_fallback(resolve_const, a, depth + 1, nodes)? else {
                return None;
            };
            let RawConst::Int(nb) = eval_literal_fallback(resolve_const, b, depth + 1, nodes)? else {
                return None;
            };
            let (ia, ib) = (i32::try_from(na).ok()?, i32::try_from(nb).ok()?);
            let res = match op {
                B::Plus => ia.checked_add(ib)?,
                B::Minus => ia.checked_sub(ib)?,
                B::Mul => ia.checked_mul(ib)?,
                _ => unreachable!(),
            };
            Some(RawConst::Int(i128::from(res)))
        }
        (B::DotDot, [a, b]) => {
            let RawConst::Int(na) = eval_literal_fallback(resolve_const, a, depth + 1, nodes)? else {
                return None;
            };
            let RawConst::Int(nb) = eval_literal_fallback(resolve_const, b, depth + 1, nodes)? else {
                return None;
            };
            let (lo, hi) = (i32::try_from(na).ok()?, i32::try_from(nb).ok()?);
            charge_node(nodes)?;
            if hi < lo {
                return Some(RawConst::Set(Vec::new()));
            }
            let len = i128::from(hi) - i128::from(lo) + 1;
            if len > MAX_SET_CARD as i128 {
                return None;
            }
            let mut xs = Vec::with_capacity(len as usize);
            for k in lo..=hi {
                charge_node(nodes)?;
                xs.push(RawConst::Int(i128::from(k)));
            }
            Some(RawConst::Set(xs))
        }
        (B::ColonGt, [k, v]) => {
            charge_node(nodes)?;
            let rk = eval_literal_fallback(resolve_const, k, depth + 1, nodes)?;
            let rv = eval_literal_fallback(resolve_const, v, depth + 1, nodes)?;
            Some(RawConst::Fn(vec![(rk, rv)]))
        }
        (B::AtAt, [a, b]) => {
            charge_node(nodes)?;
            let RawConst::Fn(mut fa) = eval_literal_fallback(resolve_const, a, depth + 1, nodes)? else {
                return None;
            };
            let RawConst::Fn(fb) = eval_literal_fallback(resolve_const, b, depth + 1, nodes)? else {
                return None;
            };
            for (k, v) in fb {
                if !fa.iter().any(|(ek, _)| ek == &k) {
                    if fa.len() >= MAX_SET_CARD {
                        return None;
                    }
                    fa.push((k, v));
                }
            }
            Some(RawConst::Fn(fa))
        }
        _ => None,
    }
}

fn cfg_to_raw_const(v: &CfgValue, depth: usize, nodes: &mut usize) -> Option<RawConst> {
    if depth > MAX_CONST_DEPTH {
        return None;
    }
    charge_node(nodes)?;
    match v {
        CfgValue::Bool(b) => Some(RawConst::Bool(*b)),
        CfgValue::Int(n) => {
            i32::try_from(*n).ok()?;
            Some(RawConst::Int(i128::from(*n)))
        }
        CfgValue::Str(s) => Some(RawConst::Str(Arc::from(s.as_str()))),
        CfgValue::ModelValue(m) => Some(RawConst::Model(Arc::from(m.as_str()))),
        CfgValue::Tuple(es) => {
            if depth >= MAX_CONST_DEPTH || es.len() > MAX_SET_CARD {
                return None;
            }
            let xs = es.iter().map(|x| cfg_to_raw_const(x, depth + 1, nodes)).collect::<Option<_>>()?;
            Some(RawConst::Seq(xs))
        }
        CfgValue::Set(es) => {
            if depth >= MAX_CONST_DEPTH || es.len() > MAX_SET_CARD {
                return None;
            }
            let xs = es.iter().map(|x| cfg_to_raw_const(x, depth + 1, nodes)).collect::<Option<_>>()?;
            Some(RawConst::Set(xs))
        }
    }
}

fn lookup_key(groups: &[GroupInfo], kind: SymGroupKind, name: &str) -> Option<(usize, usize)> {
    for (gi, g) in groups.iter().enumerate() {
        if g.kind == kind {
            if let Some(pos) = g.keys.iter().position(|k| k.as_ref() == name) {
                return Some((gi, pos));
            }
        }
    }
    None
}

fn map_str_atom(groups: &[GroupInfo], all_keys: &MovedKeys, s: &Arc<str>) -> Option<ConstVal> {
    if let Some((gi, idx)) = lookup_key(groups, SymGroupKind::Str, s) {
        Some(ConstVal::Key(gi, idx))
    } else if all_keys.contains_str(s) {
        None
    } else {
        Some(ConstVal::Atom(AtomKey::Str(s.clone())))
    }
}

fn map_model_atom(groups: &[GroupInfo], all_keys: &MovedKeys, m: &Arc<str>) -> Option<ConstVal> {
    if let Some((gi, idx)) = lookup_key(groups, SymGroupKind::Model, m) {
        Some(ConstVal::Key(gi, idx))
    } else if all_keys.contains_model(m) {
        None
    } else {
        Some(ConstVal::Atom(AtomKey::Model(m.clone())))
    }
}

const MAX_COMPARABILITY_STEPS: usize = 65_536;

fn all_pairwise_comparable(groups: &[GroupInfo], vals: &[&ConstVal]) -> bool {
    let mut budget = MAX_COMPARABILITY_STEPS;
    for i in 0..vals.len() {
        for j in (i + 1)..vals.len() {
            if !vals_comparable(groups, vals[i], vals[j], &mut budget) {
                return false;
            }
        }
    }
    true
}

fn raw_to_const_val(raw: &RawConst, groups: &[GroupInfo], all_keys: &MovedKeys, depth: usize, nodes: &mut usize) -> Option<ConstVal> {
    if depth > MAX_CONST_DEPTH {
        return None;
    }
    charge_node(nodes)?;
    match raw {
        RawConst::Bool(b) => Some(ConstVal::Atom(AtomKey::Bool(*b))),
        RawConst::Int(n) => {
            i32::try_from(*n).ok()?;
            Some(ConstVal::Atom(AtomKey::Int(*n)))
        }
        RawConst::Str(s) => map_str_atom(groups, all_keys, s),
        RawConst::Model(m) => map_model_atom(groups, all_keys, m),
        RawConst::Seq(xs) => {
            if depth >= MAX_CONST_DEPTH || xs.len() > MAX_SET_CARD {
                return None;
            }
            let out = xs.iter().map(|x| raw_to_const_val(x, groups, all_keys, depth + 1, nodes)).collect::<Option<_>>()?;
            Some(ConstVal::Seq(out))
        }
        RawConst::Set(xs) => {
            if depth >= MAX_CONST_DEPTH || xs.len() > MAX_SET_CARD {
                return None;
            }
            let mut vals = Vec::with_capacity(xs.len());
            for x in xs {
                vals.push(raw_to_const_val(x, groups, all_keys, depth + 1, nodes)?);
            }
            let refs: Vec<&ConstVal> = vals.iter().collect();
            if !all_pairwise_comparable(groups, &refs) {
                return None;
            }
            let set: BTreeSet<ConstVal> = vals.into_iter().collect();
            Some(ConstVal::Set(set))
        }
        RawConst::Record(fields) => {
            if depth >= MAX_CONST_DEPTH || fields.len() > MAX_SET_CARD {
                return None;
            }
            if fields.is_empty() {
                return Some(ConstVal::Seq(Vec::new()));
            }
            let mut map = BTreeMap::new();
            for (name, val) in fields {
                charge_node(nodes)?;
                let k = map_str_atom(groups, all_keys, name)?;
                let v = raw_to_const_val(val, groups, all_keys, depth + 1, nodes)?;
                if map.insert(k, v).is_some() {
                    return None;
                }
            }
            Some(ConstVal::Fn(map))
        }
        RawConst::Fn(pairs) => {
            if depth >= MAX_CONST_DEPTH || pairs.len() > MAX_SET_CARD {
                return None;
            }
            if pairs.is_empty() {
                return Some(ConstVal::Seq(Vec::new()));
            }
            let mut converted = Vec::with_capacity(pairs.len());
            for (k, v) in pairs {
                let vk = raw_to_const_val(k, groups, all_keys, depth + 1, nodes)?;
                let vv = raw_to_const_val(v, groups, all_keys, depth + 1, nodes)?;
                converted.push((vk, vv));
            }
            let key_refs: Vec<&ConstVal> = converted.iter().map(|(k, _)| k).collect();
            if !all_pairwise_comparable(groups, &key_refs) {
                return None;
            }
            let mut map = BTreeMap::new();
            for (k, v) in converted {
                if map.insert(k, v).is_some() {
                    return None;
                }
            }
            // Normalize `1..=n` integer-domain functions to canonical `Seq` even
            // if a custom `ConstOracle` returned `RawConst::Fn` for one.
            let is_one_to_n = map.keys().enumerate().all(|(i, k)| matches!(k, ConstVal::Atom(AtomKey::Int(n)) if *n == (i as i128) + 1));
            if is_one_to_n {
                let seq = map.into_values().collect();
                return Some(ConstVal::Seq(seq));
            }
            Some(ConstVal::Fn(map))
        }
    }
}

pub(in crate::optimize::phase) fn is_record_map(m: &BTreeMap<ConstVal, ConstVal>) -> bool {
    !m.is_empty() && m.keys().all(|k| matches!(k, ConstVal::Atom(AtomKey::Str(_))))
}

fn collect_pos_leaves(val: &ConstVal, out: &mut IntLeafCollector<Arc<str>>) {
    match val {
        ConstVal::Atom(AtomKey::Int(n)) => out.record_int(i32::try_from(*n).ok()),
        ConstVal::Atom(_) | ConstVal::Key(_, _) => out.record_non_int(),
        ConstVal::Seq(xs) => out.visit_seq(xs, collect_pos_leaves),
        ConstVal::Set(xs) => out.visit_set(xs, collect_pos_leaves),
        ConstVal::Fn(map) => {
            if is_record_map(map) {
                out.visit_record(
                    map.iter().map(|(k, v)| {
                        let ConstVal::Atom(AtomKey::Str(f)) = k else { unreachable!() };
                        (f.clone(), v)
                    }),
                    collect_pos_leaves,
                );
            } else {
                out.visit_fn(map.keys(), map.values(), collect_pos_leaves, collect_pos_leaves);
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

fn lift_int_leaves(val: &ConstVal, groups: &[GroupInfo], gens: &[Vec<Vec<usize>>]) -> Option<ConstVal> {
    let mut collector = IntLeafCollector::new();
    collect_pos_leaves(val, &mut collector);
    let mut lifts: BTreeMap<Vec<PosStep>, usize> = BTreeMap::new();
    for (pos, vals) in collector.into_leaves() {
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
        return None;
    }
    let lifted = apply_int_lift(val, &mut Vec::new(), &lifts, groups);
    gens.iter().all(|g| lifted.fixed_by(g)).then_some(lifted)
}

fn matches_one_to_n_int_group(len: usize, groups: &[GroupInfo]) -> bool {
    let Ok(n) = i32::try_from(len) else { return false };
    if n < 2 {
        return false;
    }
    groups.iter().any(|g| {
        g.kind == SymGroupKind::Int && g.int_key_set.len() == len && g.int_key_set.first() == Some(&1) && g.int_key_set.last() == Some(&n)
    })
}

/// Expand any non-constant `ConstVal::Seq` whose `1..=n` domain coincides with
/// a `SymGroupKind::Int` group back into `ConstVal::Fn` with explicit `1..=n`
/// integer keys so `lift_int_leaves` can lift both domain and range uniformly
/// regardless of whether the spec wrote `1 :> 2 @@ ...`, `[i \in Node |-> ...]`,
/// or `<<2, 3, ...>>`.
fn expand_int_group_seqs(val: &ConstVal, groups: &[GroupInfo]) -> (ConstVal, bool) {
    match val {
        ConstVal::Atom(_) | ConstVal::Key(_, _) => (val.clone(), false),
        ConstVal::Seq(xs) => {
            let mut any_child = false;
            let mut elems = Vec::with_capacity(xs.len());
            for x in xs {
                let (ex, ch) = expand_int_group_seqs(x, groups);
                any_child |= ch;
                elems.push(ex);
            }
            let non_const = elems.first().is_some_and(|first| elems.iter().any(|e| e != first));
            if non_const && matches_one_to_n_int_group(elems.len(), groups) {
                let map = elems.into_iter().enumerate().map(|(i, v)| (ConstVal::Atom(AtomKey::Int((i + 1) as i128)), v)).collect();
                (ConstVal::Fn(map), true)
            } else {
                (ConstVal::Seq(elems), any_child)
            }
        }
        ConstVal::Set(xs) => {
            let mut any_child = false;
            let mut out = BTreeSet::new();
            for x in xs {
                let (ex, ch) = expand_int_group_seqs(x, groups);
                any_child |= ch;
                out.insert(ex);
            }
            (ConstVal::Set(out), any_child)
        }
        ConstVal::Fn(map) => {
            let mut any_child = false;
            let mut out = BTreeMap::new();
            for (k, v) in map {
                let (ek, ck) = expand_int_group_seqs(k, groups);
                let (ev, cv) = expand_int_group_seqs(v, groups);
                any_child |= ck || cv;
                out.insert(ek, ev);
            }
            (ConstVal::Fn(out), any_child)
        }
    }
}

fn lift_int_keys_for_generators(val: ConstVal, groups: &[GroupInfo], gens: &[Vec<Vec<usize>>]) -> ConstVal {
    if let Some(lifted) = lift_int_leaves(&val, groups, gens) {
        return lifted;
    }
    let (expanded, changed) = expand_int_group_seqs(&val, groups);
    if changed {
        if let Some(lifted) = lift_int_leaves(&expanded, groups, gens) {
            return lifted;
        }
    }
    val
}

fn key_mv_type(groups: &[GroupInfo], g: usize, i: usize) -> Option<MvType> {
    let info = groups.get(g)?;
    match info.kind {
        SymGroupKind::Model => Some(MvType::of_name(info.keys.get(i)?)),
        SymGroupKind::Str | SymGroupKind::Int => None,
    }
}

fn vals_comparable(groups: &[GroupInfo], a: &ConstVal, b: &ConstVal, budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match (a, b) {
        (ConstVal::Atom(AtomKey::Int(_)), ConstVal::Atom(AtomKey::Int(_)))
        | (ConstVal::Atom(AtomKey::Bool(_)), ConstVal::Atom(AtomKey::Bool(_)))
        | (ConstVal::Atom(AtomKey::Decimal(_)), ConstVal::Atom(AtomKey::Decimal(_)))
        | (ConstVal::Atom(AtomKey::Str(_)), ConstVal::Atom(AtomKey::Str(_))) => true,
        (ConstVal::Atom(AtomKey::Str(_)), ConstVal::Key(g, i)) | (ConstVal::Key(g, i), ConstVal::Atom(AtomKey::Str(_))) => {
            match groups.get(*g).map(|gi| gi.kind) {
                Some(SymGroupKind::Str) => true,
                Some(SymGroupKind::Model) => key_mv_type(groups, *g, *i) == Some(MvType::Untyped),
                _ => false,
            }
        }
        (ConstVal::Key(g1, i1), ConstVal::Key(g2, i2)) => match (groups.get(*g1).map(|g| g.kind), groups.get(*g2).map(|g| g.kind)) {
            (Some(SymGroupKind::Int), Some(SymGroupKind::Int)) => g1 == g2,
            (Some(SymGroupKind::Str), Some(SymGroupKind::Str)) => true,
            (Some(SymGroupKind::Model), Some(SymGroupKind::Model)) => {
                mv_types_comparable(key_mv_type(groups, *g1, *i1), key_mv_type(groups, *g2, *i2))
            }
            (Some(SymGroupKind::Model), Some(SymGroupKind::Str)) => key_mv_type(groups, *g1, *i1) == Some(MvType::Untyped),
            (Some(SymGroupKind::Str), Some(SymGroupKind::Model)) => key_mv_type(groups, *g2, *i2) == Some(MvType::Untyped),
            _ => false,
        },
        (ConstVal::Atom(AtomKey::Model(m)), other) | (other, ConstVal::Atom(AtomKey::Model(m))) => {
            let mt = MvType::of_name(m);
            match other {
                ConstVal::Atom(AtomKey::Model(m2)) => mv_types_comparable(Some(mt), Some(MvType::of_name(m2))),
                ConstVal::Key(g, i) if groups.get(*g).is_some_and(|gi| gi.kind == SymGroupKind::Model) => {
                    mv_types_comparable(Some(mt), key_mv_type(groups, *g, *i))
                }
                _ => mt == MvType::Untyped,
            }
        }
        (ConstVal::Key(g, i), _) | (_, ConstVal::Key(g, i)) if groups.get(*g).is_some_and(|gi| gi.kind == SymGroupKind::Model) => {
            key_mv_type(groups, *g, *i) == Some(MvType::Untyped)
        }
        (ConstVal::Seq(xs), ConstVal::Seq(ys)) => {
            xs.len() != ys.len() || xs.iter().zip(ys).all(|(x, y)| vals_comparable(groups, x, y, budget))
        }
        (ConstVal::Set(xs), ConstVal::Set(ys)) => xs.iter().all(|x| ys.iter().all(|y| vals_comparable(groups, x, y, budget))),
        (ConstVal::Fn(mx), ConstVal::Fn(my)) => {
            mx.keys().all(|kx| my.keys().all(|ky| vals_comparable(groups, kx, ky, budget)))
                && mx.iter().all(|(kx, vx)| my.get(kx).is_none_or(|vy| vals_comparable(groups, vx, vy, budget)))
        }
        (ConstVal::Seq(xs), ConstVal::Fn(m)) | (ConstVal::Fn(m), ConstVal::Seq(xs)) => {
            let int_sample = ConstVal::Atom(AtomKey::Int(1));
            m.keys().all(|k| vals_comparable(groups, &int_sample, k, budget))
                && xs.iter().enumerate().all(|(i, vx)| {
                    m.get(&ConstVal::Atom(AtomKey::Int((i + 1) as i128))).is_none_or(|vy| vals_comparable(groups, vx, vy, budget))
                })
        }
        _ => false,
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
            Some(Shape::Model { groups: 0, mv_type: MvType::of_name(m), unmoved: Some(Arc::new(BTreeSet::from([m.clone()]))) })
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
                    Some(Shape::Model {
                        groups: 1u16 << *gi,
                        mv_type: mv_type.unwrap_or(MvType::Unknown),
                        unmoved: Some(Shape::empty_str_set()),
                    })
                }
                SymGroupKind::Str => Some(Shape::Str { groups: 1u16 << *gi, unmoved: Some(Shape::empty_str_set()) }),
                SymGroupKind::Int => Some(Shape::IntKey { groups: 1u16 << *gi }),
            }
        }
        ConstVal::Seq(xs) => {
            let elems: Vec<Shape> = xs.iter().map(|x| const_val_to_shape(x, groups)).collect::<Option<_>>()?;
            Some(Shape::tuple(elems))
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
            if is_record_map(map) {
                let mut fields = BTreeMap::new();
                for (k, v) in map {
                    let ConstVal::Atom(AtomKey::Str(name)) = k else { return None };
                    fields.insert(name.clone(), const_val_to_shape(v, groups)?);
                }
                return Some(Shape::record(fields));
            }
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
            for t in ts.iter() {
                prod = prod.checked_mul(exact_shape_cardinality(t, groups)?)?;
            }
            Some(prod)
        }
        Shape::Record(fs) => {
            let mut prod = 1usize;
            for s in fs.values() {
                prod = prod.checked_mul(exact_shape_cardinality(s, groups)?)?;
            }
            Some(prod)
        }
        Shape::Union(us)
            if us.iter().enumerate().all(|(i, a)| us[i + 1..].iter().all(|b| super::super::sym_totality::disjoint_shapes(a, b))) =>
        {
            let mut total = 0usize;
            for u in us.iter() {
                total = total.checked_add(exact_shape_cardinality(u, groups)?)?;
            }
            Some(total)
        }
        _ => None,
    }
}
