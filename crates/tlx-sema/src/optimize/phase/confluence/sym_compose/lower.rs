//! Recursive `SlotTree` layout tagging, `SymGroupKind::Int` binding
//! disambiguation, upward-monotone set guard lowering (`SymMonoGuard`),
//! anti-monotone set-element predicate lowering, and `RuleIr` table
//! construction for composed `GeneratedConfluenceSymmetry` certificates.

use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use crate::builtins::Builtin as B;
use crate::hir::{ExceptKey, Expr, ExprKind, LocalId, Span, VarId};

use super::super::analyze::{ConfluenceAnalysis, TauNatOp};
use super::super::mono::{MonoGuardAst, SetOp, DUMMY_MONO_LOCAL};
use crate::optimize::phase::action_dep::{NormalizedAction, SlotRef, SlotTree};
use crate::optimize::phase::domain::{cfg_atom, Atom};
use crate::optimize::phase::equiv_sym::ir::{ExprId, FormId, SetPredId};
use crate::optimize::phase::equiv_sym::lower::{LowerCtx, LowerScope};
use crate::optimize::phase::equiv_sym::sort_check::SortTy;
use crate::optimize::phase::equiv_sym::{self, AtomKey, GroupInfo, MovedKeys};
use crate::optimize::phase::{try_subst_locals, unwrap_tlc_eval, CheckSpec, ScalarsetLayout, SymGroupKind};

pub(super) type SymKey = (usize, usize);
pub(super) type KeyTag = (usize, Vec<SymKey>);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum MapKeyDesc {
    Key(SymKey),
    Atom(usize),
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum VarLayoutDesc {
    Scalar(SlotRef),
    Map(Vec<(MapKeyDesc, VarLayoutDesc)>),
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum SymMonoGuardDesc {
    Truth,
    Mem { slot: usize, expr_id: usize },
    Some { slot: usize, form_id: usize },
    Subset { set_pred_id: usize, slot: usize },
    CardGe { slot: usize, form_id: usize, min_card: usize },
    Conj(Box<SymMonoGuardDesc>, Box<SymMonoGuardDesc>),
    Disj(Box<SymMonoGuardDesc>, Box<SymMonoGuardDesc>),
}

impl SymMonoGuardDesc {
    pub(super) fn perm(&self, p_s: &[usize]) -> Self {
        match self {
            Self::Truth => Self::Truth,
            Self::Mem { slot, expr_id } => Self::Mem { slot: p_s[*slot], expr_id: *expr_id },
            Self::Some { slot, form_id } => Self::Some { slot: p_s[*slot], form_id: *form_id },
            Self::Subset { set_pred_id, slot } => Self::Subset { set_pred_id: *set_pred_id, slot: p_s[*slot] },
            Self::CardGe { slot, form_id, min_card } => Self::CardGe { slot: p_s[*slot], form_id: *form_id, min_card: *min_card },
            Self::Conj(a, b) => Self::Conj(Box::new(a.perm(p_s)), Box::new(b.perm(p_s))),
            Self::Disj(a, b) => Self::Disj(Box::new(a.perm(p_s)), Box::new(b.perm(p_s))),
        }
    }

    pub(super) fn fam_shape(&self, set_info: &[Option<KeyTag>]) -> SymMonoGuardDesc {
        let slot_fam = |s: usize| set_info.get(s).and_then(|o| o.as_ref().map(|(f, _)| *f)).unwrap_or(usize::MAX - s);
        match self {
            Self::Truth => Self::Truth,
            Self::Mem { slot, expr_id } => Self::Mem { slot: slot_fam(*slot), expr_id: *expr_id },
            Self::Some { slot, form_id } => Self::Some { slot: slot_fam(*slot), form_id: *form_id },
            Self::Subset { set_pred_id, slot } => Self::Subset { set_pred_id: *set_pred_id, slot: slot_fam(*slot) },
            Self::CardGe { slot, form_id, min_card } => Self::CardGe { slot: slot_fam(*slot), form_id: *form_id, min_card: *min_card },
            Self::Conj(a, b) => Self::Conj(Box::new(a.fam_shape(set_info)), Box::new(b.fam_shape(set_info))),
            Self::Disj(a, b) => Self::Disj(Box::new(a.fam_shape(set_info)), Box::new(b.fam_shape(set_info))),
        }
    }
}

pub(super) struct ActionPartition {
    pub moved: Vec<(LocalId, SymKey)>,
    pub fixed: HashMap<LocalId, Expr>,
}

/// Interned Lean AST table storing both the arena node ID (for `sort_check` /
/// `ir_form_stutter_true`) and its rendered Lean string (for deduplication and output).
pub(super) struct InternTable<Id> {
    pub ids: Vec<Id>,
    pub rendered: Vec<String>,
    by_str: HashMap<String, usize>,
}

impl<Id: Copy> InternTable<Id> {
    pub(super) fn new() -> Self {
        Self { ids: Vec::new(), rendered: Vec::new(), by_str: HashMap::new() }
    }

    pub(super) fn intern(&mut self, id: Id, s: String) -> usize {
        if let Some(&idx) = self.by_str.get(&s) {
            return idx;
        }
        let idx = self.ids.len();
        self.ids.push(id);
        self.rendered.push(s.clone());
        self.by_str.insert(s, idx);
        idx
    }
}

pub(super) struct ComposedModel {
    pub phase_info: Vec<Option<KeyTag>>,
    pub data_info: Vec<Option<KeyTag>>,
    pub nat_info: Vec<Option<KeyTag>>,
    pub set_info: Vec<Option<KeyTag>>,
    pub act_info: Vec<Option<KeyTag>>,
    pub var_layout: Vec<VarLayoutDesc>,
    pub phase_atom_id: Vec<Vec<Option<usize>>>,
    pub set_elem_sorts: Vec<SortTy>,
    pub init_form: (FormId, String),
    pub obs_form: (FormId, String),
    pub init_obs_form: (FormId, String),
    pub constraint_form: (FormId, String),
    pub action_constraint_form: (FormId, String),
    pub action_obs_form: (FormId, String),
    pub act_witness_arity: Vec<usize>,
    pub act_witness_sorts: Vec<Vec<SortTy>>,
    pub act_form_id: Vec<usize>,
    pub act_forms: InternTable<FormId>,
    pub act_mono_guard: Vec<SymMonoGuardDesc>,
    pub tau_guard_id: Vec<usize>,
    pub tau_guard_forms: InternTable<FormId>,
    pub tau_mono_guard: Vec<SymMonoGuardDesc>,
    pub tau_cond_id: Vec<BTreeMap<usize, usize>>,
    pub tau_cond_forms: InternTable<FormId>,
    pub tau_data_id: Vec<Vec<usize>>,
    pub tau_data_exprs: InternTable<ExprId>,
    pub tau_nat_id: Vec<Vec<usize>>,
    pub tau_nat_exprs: InternTable<ExprId>,
    pub tau_set_add_id: Vec<Vec<usize>>,
    pub tau_set_add_exprs: InternTable<ExprId>,
    pub tau_set_other_id: Vec<Vec<usize>>,
    pub tau_set_other_exprs: InternTable<ExprId>,
    pub mono_exprs: InternTable<ExprId>,
    pub mono_forms: InternTable<FormId>,
    pub mono_set_preds: InternTable<SetPredId>,
    pub obs_set_elem_id: Vec<usize>,
    pub obs_set_elem_forms: InternTable<FormId>,
}

/// Path step from a state variable to a leaf `Set` slot, used to reconstruct a
/// typed HIR slot-access expression for `LowerScope::bind_local`.
#[derive(Clone)]
enum SetPathStep {
    SymMapKey(usize),
    FixedAtom(Atom),
    Field(Arc<str>),
}

#[derive(Clone)]
struct SetSlotOrigin {
    var: VarId,
    steps: Vec<SetPathStep>,
}

pub(super) fn lookup_non_int_sym_key(atom: &Atom, groups: &[GroupInfo]) -> Option<SymKey> {
    for (gi, g) in groups.iter().enumerate() {
        let key_str = match (g.kind, atom) {
            (SymGroupKind::Model, Atom::Model(m)) => m.as_ref(),
            (SymGroupKind::Str, Atom::Str(s)) => s.as_ref(),
            _ => continue,
        };
        if let Some(ki) = g.keys.iter().position(|k| k.as_ref() == key_str) {
            return Some((gi, ki));
        }
    }
    None
}

fn lookup_int_sym_key(n: i128, group_idx: usize, groups: &[GroupInfo]) -> Option<SymKey> {
    let g = groups.get(group_idx)?;
    if g.kind != SymGroupKind::Int {
        return None;
    }
    let val = i32::try_from(n).ok()?;
    let ki = g.int_keys.iter().position(|&k| k == val)?;
    Some((group_idx, ki))
}

/// Partition one ground action's `(LocalId, CfgValue)` bindings into moved
/// symmetry keys (`Model`, `Str`, or layout-identified `SymGroupKind::Int`) and
/// fixed constant substitutions.
pub(super) fn partition_action_bindings(
    expr: &Expr,
    bindings: &[(LocalId, CfgValue)],
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<ActionPartition> {
    let mut moved: Vec<(LocalId, SymKey)> = Vec::new();
    let mut fixed: HashMap<LocalId, Expr> = HashMap::new();
    for (lid, val) in bindings {
        let atom = cfg_atom(val)?;
        if let Some(sk) = lookup_non_int_sym_key(&atom, groups) {
            moved.push((*lid, sk));
            continue;
        }
        if let (Atom::Num(n), Some(layouts)) = (&atom, var_layouts) {
            if let Some(gi) = infer_local_int_group(expr, *lid, layouts) {
                let sk = lookup_int_sym_key(*n, gi, groups)?;
                moved.push((*lid, sk));
                continue;
            }
        }
        AtomKey::from_key_free_atom(&atom, all_keys)?;
        fixed.insert(*lid, Expr::new(ExprKind::CfgLiteral(Arc::new(val.clone())), Span::default()));
    }
    moved.sort_by_key(|(lid, _)| *lid);
    Some(ActionPartition { moved, fixed })
}

/// Infer whether `target` local is used in a `SymGroupKind::Int` scalarset
/// position of `expr` (indexing an `IntKey(gi)` map/EXCEPT, compared against an
/// `IntKey(gi)` expression, or tested for membership in a `Set(IntKey(gi))`).
fn infer_local_int_group(expr: &Expr, target: LocalId, var_layouts: &[ScalarsetLayout]) -> Option<usize> {
    fn resolve_layout<'a>(e: &Expr, var_layouts: &'a [ScalarsetLayout], depth: usize) -> Option<&'a ScalarsetLayout> {
        if depth >= 32 {
            return None;
        }
        let e = unwrap_tlc_eval(e);
        match &*e.kind {
            ExprKind::Var(v) => var_layouts.get(v.idx()),
            ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => resolve_layout(&args[0], var_layouts, depth + 1),
            ExprKind::FnApp { func, args } if args.len() == 1 => match resolve_layout(func, var_layouts, depth + 1)? {
                ScalarsetLayout::Func { range, .. } => Some(range),
                ScalarsetLayout::Seq(elem) => Some(elem),
                ScalarsetLayout::Plain => Some(&ScalarsetLayout::Plain),
                _ => None,
            },
            ExprKind::Field { record, field } => match resolve_layout(record, var_layouts, depth + 1)? {
                ScalarsetLayout::Record(fs) => fs.get(field),
                ScalarsetLayout::Plain => Some(&ScalarsetLayout::Plain),
                _ => None,
            },
            _ => None,
        }
    }

    fn is_target(e: &Expr, target: LocalId) -> bool {
        matches!(&*unwrap_tlc_eval(e).kind, ExprKind::Local(l) if *l == target)
    }

    fn walk(e: &Expr, target: LocalId, var_layouts: &[ScalarsetLayout], depth: usize) -> Option<usize> {
        if depth >= 64 {
            return None;
        }
        let e = unwrap_tlc_eval(e);
        match &*e.kind {
            ExprKind::FnApp { func, args } if args.len() == 1 => {
                if is_target(&args[0], target) {
                    if let Some(ScalarsetLayout::Func { dom, .. }) = resolve_layout(func, var_layouts, 0) {
                        if let ScalarsetLayout::IntKey(gi) = &**dom {
                            return Some(usize::from(*gi));
                        }
                    }
                }
                walk(func, target, var_layouts, depth + 1).or_else(|| walk(&args[0], target, var_layouts, depth + 1))
            }
            ExprKind::Except { base, updates } => {
                let base_lay = resolve_layout(base, var_layouts, 0);
                for (path, rhs) in updates {
                    let mut cur = base_lay;
                    for step in path {
                        match step {
                            ExceptKey::Index(ixs) if ixs.len() == 1 => {
                                if is_target(&ixs[0], target) {
                                    if let Some(ScalarsetLayout::Func { dom, .. }) = cur {
                                        if let ScalarsetLayout::IntKey(gi) = &**dom {
                                            return Some(usize::from(*gi));
                                        }
                                    }
                                }
                                if let Some(g) = walk(&ixs[0], target, var_layouts, depth + 1) {
                                    return Some(g);
                                }
                                cur = cur.and_then(|l| match l {
                                    ScalarsetLayout::Func { range, .. } => Some(&**range),
                                    ScalarsetLayout::Seq(elem) => Some(&**elem),
                                    _ => None,
                                });
                            }
                            ExceptKey::Index(ixs) => {
                                for ix in ixs {
                                    if let Some(g) = walk(ix, target, var_layouts, depth + 1) {
                                        return Some(g);
                                    }
                                }
                                cur = None;
                            }
                            ExceptKey::Field(f) => {
                                cur = cur.and_then(|l| match l {
                                    ScalarsetLayout::Record(fs) => fs.get(f),
                                    _ => None,
                                });
                            }
                        }
                    }
                    if let Some(g) = walk(rhs, target, var_layouts, depth + 1) {
                        return Some(g);
                    }
                }
                walk(base, target, var_layouts, depth + 1)
            }
            ExprKind::Builtin { op: B::Eq | B::Neq, args } if args.len() == 2 => {
                for (a, b) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                    if is_target(a, target) {
                        if let Some(ScalarsetLayout::IntKey(gi)) = resolve_layout(b, var_layouts, 0) {
                            return Some(usize::from(*gi));
                        }
                    }
                }
                walk(&args[0], target, var_layouts, depth + 1).or_else(|| walk(&args[1], target, var_layouts, depth + 1))
            }
            ExprKind::Builtin { op: B::In | B::NotIn, args } if args.len() == 2 => {
                if is_target(&args[0], target) {
                    if let Some(ScalarsetLayout::Set(elem)) = resolve_layout(&args[1], var_layouts, 0) {
                        if let ScalarsetLayout::IntKey(gi) = &**elem {
                            return Some(usize::from(*gi));
                        }
                    }
                }
                walk(&args[0], target, var_layouts, depth + 1).or_else(|| walk(&args[1], target, var_layouts, depth + 1))
            }
            ExprKind::And(es) | ExprKind::Or(es) | ExprKind::Tuple(es) | ExprKind::SetEnum(es) => {
                es.iter().find_map(|x| walk(x, target, var_layouts, depth + 1))
            }
            ExprKind::Builtin { args, .. } => args.iter().find_map(|x| walk(x, target, var_layouts, depth + 1)),
            ExprKind::Field { record, .. } => walk(record, target, var_layouts, depth + 1),
            ExprKind::FnApp { func, args } => {
                walk(func, target, var_layouts, depth + 1).or_else(|| args.iter().find_map(|x| walk(x, target, var_layouts, depth + 1)))
            }
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => fs.iter().find_map(|(_, v)| walk(v, target, var_layouts, depth + 1)),
            ExprKind::If { cond, then, els } => walk(cond, target, var_layouts, depth + 1)
                .or_else(|| walk(then, target, var_layouts, depth + 1))
                .or_else(|| walk(els, target, var_layouts, depth + 1)),
            ExprKind::Case { arms, other } => arms
                .iter()
                .find_map(|(c, b)| walk(c, target, var_layouts, depth + 1).or_else(|| walk(b, target, var_layouts, depth + 1)))
                .or_else(|| other.as_ref().and_then(|o| walk(o, target, var_layouts, depth + 1))),
            ExprKind::Quant { bounds, body, .. } | ExprKind::FnConstruct { bounds, body } => bounds
                .iter()
                .find_map(|b| walk(&b.set, target, var_layouts, depth + 1))
                .or_else(|| walk(body, target, var_layouts, depth + 1)),
            ExprKind::SetMap { expr, bounds } => bounds
                .iter()
                .find_map(|b| walk(&b.set, target, var_layouts, depth + 1))
                .or_else(|| walk(expr, target, var_layouts, depth + 1)),
            ExprKind::SetFilter { bound, pred } => {
                walk(&bound.set, target, var_layouts, depth + 1).or_else(|| walk(pred, target, var_layouts, depth + 1))
            }
            ExprKind::Choose { set, body, .. } => {
                set.as_ref().and_then(|s| walk(s, target, var_layouts, depth + 1)).or_else(|| walk(body, target, var_layouts, depth + 1))
            }
            ExprKind::FnSet { domain, range } => {
                walk(domain, target, var_layouts, depth + 1).or_else(|| walk(range, target, var_layouts, depth + 1))
            }
            _ => None,
        }
    }
    walk(expr, target, var_layouts, 0)
}

struct SlotLayoutTags {
    phase_info: Vec<Option<KeyTag>>,
    data_info: Vec<Option<KeyTag>>,
    nat_info: Vec<Option<KeyTag>>,
    set_info: Vec<Option<KeyTag>>,
    var_layout: Vec<VarLayoutDesc>,
    phase_atom_id: Vec<Vec<Option<usize>>>,
    set_elem_sorts: Vec<SortTy>,
    set_origins: Vec<Option<SetSlotOrigin>>,
}

struct SlotTagBuilder<'a, 'b, 'ctx> {
    ctx: &'ctx mut LowerCtx<'a>,
    groups: &'b [GroupInfo],
    all_keys: &'b MovedKeys,
    phase_info: Vec<Option<KeyTag>>,
    data_info: Vec<Option<KeyTag>>,
    nat_info: Vec<Option<KeyTag>>,
    set_info: Vec<Option<KeyTag>>,
    set_elem_sorts: Vec<SortTy>,
    set_origins: Vec<Option<SetSlotOrigin>>,
    next_fam: usize,
    fam_by_path: HashMap<(usize, Vec<MapKeyDesc>), usize>,
}

impl SlotTagBuilder<'_, '_, '_> {
    fn fam_id(&mut self, v_idx: usize, static_prefix: &[MapKeyDesc]) -> usize {
        let key = (v_idx, static_prefix.to_vec());
        if let Some(&id) = self.fam_by_path.get(&key) {
            return id;
        }
        let id = self.next_fam;
        self.next_fam += 1;
        self.fam_by_path.insert(key, id);
        id
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_tree(
        &mut self,
        v_idx: usize,
        tree: &SlotTree,
        scalar_lay: Option<&ScalarsetLayout>,
        sym_keys: &mut Vec<SymKey>,
        static_prefix: &mut Vec<MapKeyDesc>,
        set_steps: &mut Vec<SetPathStep>,
    ) -> Option<VarLayoutDesc> {
        match tree {
            SlotTree::Scalar(sr) => {
                let tag = if sym_keys.is_empty() { None } else { Some((self.fam_id(v_idx, static_prefix), sym_keys.clone())) };
                match *sr {
                    SlotRef::Phase(i) => {
                        if let Some(lay) = scalar_lay {
                            if lay.has_int_key() {
                                return None;
                            }
                        }
                        self.phase_info[i] = tag;
                    }
                    SlotRef::Data(j) => {
                        self.data_info[j] = tag;
                    }
                    SlotRef::Nat(k) => {
                        if let Some(lay) = scalar_lay {
                            if lay.has_int_key() {
                                return None;
                            }
                        }
                        self.nat_info[k] = tag;
                    }
                    SlotRef::Set(l) => {
                        self.set_info[l] = tag;
                        self.set_origins[l] = Some(SetSlotOrigin { var: VarId(v_idx as u32), steps: set_steps.clone() });
                        if let Some(lay) = scalar_lay {
                            self.set_elem_sorts[l] = match lay {
                                ScalarsetLayout::Set(elem) => SortTy::from_layout(elem, self.ctx)?,
                                ScalarsetLayout::Plain => SortTy::AnyKeyFree,
                                _ => return None,
                            };
                        }
                    }
                }
                Some(VarLayoutDesc::Scalar(*sr))
            }
            SlotTree::Map(entries) => {
                let (int_dom_group, child_lay_kind) = match scalar_lay {
                    None => (None, ChildLayout::None),
                    Some(ScalarsetLayout::Plain) => (None, ChildLayout::Plain),
                    Some(ScalarsetLayout::Func { dom, range }) => {
                        let gi = match &**dom {
                            ScalarsetLayout::IntKey(gi) => Some(usize::from(*gi)),
                            _ => None,
                        };
                        (gi, ChildLayout::Fixed(range))
                    }
                    Some(ScalarsetLayout::Seq(elem)) => (None, ChildLayout::Fixed(elem)),
                    Some(ScalarsetLayout::Tuple(ts)) => (None, ChildLayout::Tuple(ts)),
                    Some(_) => return None,
                };
                let mut pairs = Vec::with_capacity(entries.len());
                for (k_atom, child) in entries {
                    let child_lay = match child_lay_kind {
                        ChildLayout::None => None,
                        ChildLayout::Plain => Some(&ScalarsetLayout::Plain),
                        ChildLayout::Fixed(r) => Some(r),
                        ChildLayout::Tuple(ts) => {
                            let Atom::Num(n) = k_atom else { return None };
                            let idx = usize::try_from(*n).ok()?.checked_sub(1)?;
                            Some(ts.get(idx)?)
                        }
                    };
                    let sym_key = if let Some(gi) = int_dom_group {
                        let Atom::Num(n) = k_atom else { return None };
                        Some(lookup_int_sym_key(*n, gi, self.groups)?)
                    } else {
                        lookup_non_int_sym_key(k_atom, self.groups)
                    };
                    let mk = if let Some(sk) = sym_key {
                        self.ctx.mark_group_used(1u16 << sk.0);
                        let key_pos = sym_keys.len();
                        sym_keys.push(sk);
                        static_prefix.push(MapKeyDesc::Key((sk.0, 0)));
                        set_steps.push(SetPathStep::SymMapKey(key_pos));
                        MapKeyDesc::Key(sk)
                    } else {
                        let ak = AtomKey::from_key_free_atom(k_atom, self.all_keys)?;
                        let aid = self.ctx.atom_id_of(ak);
                        static_prefix.push(MapKeyDesc::Atom(aid));
                        set_steps.push(SetPathStep::FixedAtom(k_atom.clone()));
                        MapKeyDesc::Atom(aid)
                    };
                    let child_desc = self.walk_tree(v_idx, child, child_lay, sym_keys, static_prefix, set_steps)?;
                    set_steps.pop();
                    static_prefix.pop();
                    if sym_key.is_some() {
                        sym_keys.pop();
                    }
                    pairs.push((mk, child_desc));
                }
                Some(VarLayoutDesc::Map(pairs))
            }
            SlotTree::Record(fields) => {
                let mut pairs = Vec::with_capacity(fields.len());
                for (fname, child) in fields {
                    let child_lay = match scalar_lay {
                        None => None,
                        Some(ScalarsetLayout::Plain) => Some(&ScalarsetLayout::Plain),
                        Some(ScalarsetLayout::Record(rfs)) => Some(rfs.get(fname)?),
                        Some(_) => return None,
                    };
                    let fid = self.ctx.str_atom_id_checked(fname)?;
                    let mk = MapKeyDesc::Atom(fid);
                    static_prefix.push(mk);
                    set_steps.push(SetPathStep::Field(fname.clone()));
                    let child_desc = self.walk_tree(v_idx, child, child_lay, sym_keys, static_prefix, set_steps)?;
                    set_steps.pop();
                    static_prefix.pop();
                    pairs.push((mk, child_desc));
                }
                Some(VarLayoutDesc::Map(pairs))
            }
        }
    }
}

#[derive(Clone, Copy)]
enum ChildLayout<'a> {
    None,
    Plain,
    Fixed(&'a ScalarsetLayout),
    Tuple(&'a [ScalarsetLayout]),
}

fn build_slot_layout_tags(
    ctx: &mut LowerCtx<'_>,
    analysis: &ConfluenceAnalysis,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<SlotLayoutTags> {
    let layout = &analysis.layout;
    let p_count = layout.phase_slot_count();
    let s_count = layout.set_count;
    let mut builder = SlotTagBuilder {
        ctx,
        groups,
        all_keys,
        phase_info: vec![None; p_count],
        data_info: vec![None; layout.data_count],
        nat_info: vec![None; layout.nat_count],
        set_info: vec![None; s_count],
        set_elem_sorts: vec![SortTy::AnyKeyFree; s_count],
        set_origins: vec![None; s_count],
        next_fam: 0,
        fam_by_path: HashMap::new(),
    };
    let mut var_layout = Vec::with_capacity(layout.var_slots.len());
    for (v_idx, vs) in layout.var_slots.iter().enumerate() {
        let lay = var_layouts.and_then(|ls| ls.get(v_idx));
        let mut sym_keys = Vec::new();
        let mut static_prefix = Vec::new();
        let mut set_steps = Vec::new();
        var_layout.push(builder.walk_tree(v_idx, vs, lay, &mut sym_keys, &mut static_prefix, &mut set_steps)?);
    }

    let mut phase_atom_id = vec![vec![None; layout.phase_count]; p_count];
    for (p_idx, dom) in layout.phase_domains.iter().enumerate() {
        for (ph, atom) in dom.iter().enumerate() {
            let ak = AtomKey::from_key_free_atom(atom, all_keys)?;
            phase_atom_id[p_idx][ph] = Some(builder.ctx.atom_id_of(ak));
        }
    }
    Some(SlotLayoutTags {
        phase_info: builder.phase_info,
        data_info: builder.data_info,
        nat_info: builder.nat_info,
        set_info: builder.set_info,
        var_layout,
        phase_atom_id,
        set_elem_sorts: builder.set_elem_sorts,
        set_origins: builder.set_origins,
    })
}

fn atom_to_expr(atom: &Atom, sp: Span) -> Expr {
    match atom {
        Atom::Num(n) => Expr::new(ExprKind::Num(*n), sp),
        Atom::Bool(b) => Expr::new(ExprKind::Bool(*b), sp),
        Atom::Str(s) => Expr::new(ExprKind::Str(s.clone()), sp),
        Atom::Model(m) => Expr::new(ExprKind::CfgLiteral(Arc::new(CfgValue::ModelValue(m.to_string()))), sp),
    }
}

fn build_set_slot_expr(origin: &SetSlotOrigin, key_locals: &[LocalId], sp: Span) -> Option<Expr> {
    let mut e = Expr::new(ExprKind::Var(origin.var), sp);
    for step in &origin.steps {
        match step {
            SetPathStep::SymMapKey(pos) => {
                let lid = *key_locals.get(*pos)?;
                e = Expr::new(ExprKind::FnApp { func: e, args: vec![Expr::new(ExprKind::Local(lid), sp)] }, sp);
            }
            SetPathStep::FixedAtom(atom) => {
                e = Expr::new(ExprKind::FnApp { func: e, args: vec![atom_to_expr(atom, sp)] }, sp);
            }
            SetPathStep::Field(fname) => {
                e = Expr::new(ExprKind::Field { record: e, field: fname.clone() }, sp);
            }
        }
    }
    Some(e)
}

struct MonoTables {
    exprs: InternTable<ExprId>,
    forms: InternTable<FormId>,
    set_preds: InternTable<SetPredId>,
}

impl MonoTables {
    fn new() -> Self {
        Self { exprs: InternTable::new(), forms: InternTable::new(), set_preds: InternTable::new() }
    }
}

fn lower_mono_guard(
    scope: &mut LowerScope<'_, '_>,
    guard: &MonoGuardAst,
    fixed: &HashMap<LocalId, Expr>,
    tags: &SlotLayoutTags,
    mono: &mut MonoTables,
) -> Option<SymMonoGuardDesc> {
    match guard {
        MonoGuardAst::Truth => Some(SymMonoGuardDesc::Truth),
        MonoGuardAst::Mem { slot, elem } => {
            let elem_s = try_subst_locals(elem, fixed)?;
            let eid = scope.lower_expr_ir(&elem_s, false)?;
            let rendered = scope.render_expr_committed(eid)?;
            let idx = mono.exprs.intern(eid, rendered);
            Some(SymMonoGuardDesc::Mem { slot: *slot, expr_id: idx })
        }
        MonoGuardAst::Some { slot, var, pred } => {
            let fid = lower_mono_elem_pred(scope, *slot, *var, pred, fixed, tags, &mut mono.forms)?;
            Some(SymMonoGuardDesc::Some { slot: *slot, form_id: fid })
        }
        MonoGuardAst::CardGe { slot, var, pred, min_card } => {
            let fid = lower_mono_elem_pred(scope, *slot, *var, pred, fixed, tags, &mut mono.forms)?;
            Some(SymMonoGuardDesc::CardGe { slot: *slot, form_id: fid, min_card: *min_card })
        }
        MonoGuardAst::Subset { set_expr, slot } => {
            let set_s = try_subst_locals(set_expr, fixed)?;
            let spid = scope.lower_set_pred_ir(&set_s, false)?;
            let rendered = scope.render_set_pred_committed(spid)?;
            let idx = mono.set_preds.intern(spid, rendered);
            Some(SymMonoGuardDesc::Subset { set_pred_id: idx, slot: *slot })
        }
        MonoGuardAst::Conj(a, b) => {
            let la = lower_mono_guard(scope, a, fixed, tags, mono)?;
            let lb = lower_mono_guard(scope, b, fixed, tags, mono)?;
            Some(SymMonoGuardDesc::Conj(Box::new(la), Box::new(lb)))
        }
        MonoGuardAst::Disj(a, b) => {
            let la = lower_mono_guard(scope, a, fixed, tags, mono)?;
            let lb = lower_mono_guard(scope, b, fixed, tags, mono)?;
            Some(SymMonoGuardDesc::Disj(Box::new(la), Box::new(lb)))
        }
    }
}

fn lower_mono_elem_pred(
    scope: &mut LowerScope<'_, '_>,
    slot: usize,
    var: LocalId,
    pred: &Expr,
    fixed: &HashMap<LocalId, Expr>,
    tags: &SlotLayoutTags,
    mono_forms: &mut InternTable<FormId>,
) -> Option<usize> {
    let mut inner_fixed = fixed.clone();
    inner_fixed.remove(&var);
    let pred_s = try_subst_locals(pred, &inner_fixed)?;
    let (fid, rendered) = scope.with_scope(|inner| {
        if var == DUMMY_MONO_LOCAL {
            inner.push_temp();
        } else {
            let set_e = synthesize_slot_access_for_shape(tags.set_origins[slot].as_ref()?, tags.set_info[slot].as_ref(), pred.span);
            inner.bind_local(var, set_e.as_ref());
        }
        let fid = inner.lower_form_ir(&pred_s, false)?;
        let rendered = inner.render_form_committed(fid)?;
        Some((fid, rendered))
    })?;
    Some(mono_forms.intern(fid, rendered))
}

/// Build an approximate slot-access HIR expression solely for `TotalityChecker::bound_elem_info`
/// shape extraction (uses dummy atom indices where key locals aren't needed).
fn synthesize_slot_access_for_shape(origin: &SetSlotOrigin, tag: Option<&KeyTag>, sp: Span) -> Option<Expr> {
    let mut e = Expr::new(ExprKind::Var(origin.var), sp);
    for step in &origin.steps {
        match step {
            SetPathStep::SymMapKey(_) => {
                // `TotalityChecker` maps `FnApp(f, _)` to `f`'s range shape regardless of index value.
                let _ = tag;
                e = Expr::new(ExprKind::FnApp { func: e, args: vec![Expr::new(ExprKind::Num(0), sp)] }, sp);
            }
            SetPathStep::FixedAtom(atom) => {
                e = Expr::new(ExprKind::FnApp { func: e, args: vec![atom_to_expr(atom, sp)] }, sp);
            }
            SetPathStep::Field(fname) => {
                e = Expr::new(ExprKind::Field { record: e, field: fname.clone() }, sp);
            }
        }
    }
    Some(e)
}

fn lower_obs_set_elem_table(
    ctx: &mut LowerCtx<'_>,
    analysis: &ConfluenceAnalysis,
    tags: &SlotLayoutTags,
    all_keys: &MovedKeys,
) -> Option<(Vec<usize>, InternTable<FormId>)> {
    let s_count = analysis.layout.set_count;
    let mut obs_set_elem_forms = InternTable::new();
    let mut obs_set_elem_id = vec![0usize; s_count];

    for (l, (&is_anti, preds)) in analysis.obs.anti_mono_set.iter().zip(&analysis.obs.anti_mono_set_preds).enumerate() {
        if !is_anti {
            continue;
        }
        let ks: &[SymKey] = tags.set_info[l].as_ref().map_or(&[], |(_, ks)| ks.as_slice());
        let origin = tags.set_origins[l].as_ref()?;
        let mut form_ids = Vec::with_capacity(preds.len());
        for pred in preds {
            // Map each symmetric slot key in `ks` to its corresponding `LocalId` from `slot_key_locals`
            // (which aligns 1-to-1 with map-index steps `SymMapKey` | `FixedAtom`, skipping `Field`).
            let mut key_locals: Vec<Option<LocalId>> = vec![None; ks.len()];
            let mut sym_pos = 0usize;
            let mut map_idx = 0usize;
            for step in &origin.steps {
                match step {
                    SetPathStep::SymMapKey(_) => {
                        if let Some(lid) = pred.slot_key_locals.get(map_idx).copied().flatten() {
                            key_locals[sym_pos] = Some(lid);
                        }
                        sym_pos += 1;
                        map_idx += 1;
                    }
                    SetPathStep::FixedAtom(_) => {
                        map_idx += 1;
                    }
                    SetPathStep::Field(_) => {}
                }
            }
            let bound_lids: Vec<LocalId> = key_locals.iter().flatten().copied().collect();
            let mut fixed = HashMap::new();
            for (lid, atom) in &pred.aliases {
                if bound_lids.contains(lid) {
                    continue;
                }
                AtomKey::from_key_free_atom(atom, all_keys)?;
                fixed.insert(*lid, atom_to_expr(atom, pred.pred.span));
            }
            fixed.remove(&pred.var);
            let pred_s = try_subst_locals(&pred.pred, &fixed)?;

            let fid = ctx.with_scope(|scope| {
                // Push `setKeys l` in reverse so `ks[0]` sits at De Bruijn index 1 (below `x` at index 0),
                // matching `push (envOfKeys (m.setKeys l)) x` in `ConfluenceSymCertificate.lean`.
                let mut synth_lids = Vec::with_capacity(ks.len());
                for idx in (0..ks.len()).rev() {
                    let (gi, _) = ks[idx];
                    if let Some(lid) = key_locals[idx] {
                        scope.bind_sym_key(lid, gi);
                    } else {
                        scope.push_temp();
                    }
                }
                for (idx, _) in ks.iter().enumerate() {
                    synth_lids.push(key_locals[idx].unwrap_or(LocalId(u32::MAX - 1 - idx as u32)));
                }
                let set_e = if key_locals.iter().all(Option::is_some) {
                    build_set_slot_expr(origin, &synth_lids, pred.pred.span)
                } else {
                    synthesize_slot_access_for_shape(origin, tags.set_info[l].as_ref(), pred.pred.span)
                };
                if pred.var == DUMMY_MONO_LOCAL {
                    // Use `DUMMY_MONO_LOCAL` directly so `Local(DUMMY_MONO_LOCAL)` resolves to De Bruijn 0!
                    scope.bind_local(DUMMY_MONO_LOCAL, set_e.as_ref());
                } else {
                    scope.bind_local(pred.var, set_e.as_ref());
                }
                scope.lower_form_ir(&pred_s, false)
            })?;
            form_ids.push(fid);
        }
        let conj_id = ctx.ir.fold_form_conj(form_ids)?;
        let rendered = ctx.render_form_committed(conj_id)?;
        obs_set_elem_id[l] = obs_set_elem_forms.intern(conj_id, rendered);
    }

    Some((obs_set_elem_id, obs_set_elem_forms))
}

struct TauTables {
    guard_forms: InternTable<FormId>,
    guard_id: Vec<usize>,
    mono_guard: Vec<SymMonoGuardDesc>,
    cond_forms: InternTable<FormId>,
    cond_id: Vec<BTreeMap<usize, usize>>,
    data_exprs: InternTable<ExprId>,
    data_id: Vec<Vec<usize>>,
    nat_exprs: InternTable<ExprId>,
    nat_id: Vec<Vec<usize>>,
    set_add_exprs: InternTable<ExprId>,
    set_add_id: Vec<Vec<usize>>,
    set_other_exprs: InternTable<ExprId>,
    set_other_id: Vec<Vec<usize>>,
}

impl TauTables {
    fn new(tau_count: usize, d_count: usize, n_count: usize, s_count: usize) -> Self {
        Self {
            guard_forms: InternTable::new(),
            guard_id: vec![0usize; tau_count],
            mono_guard: vec![SymMonoGuardDesc::Truth; tau_count],
            cond_forms: InternTable::new(),
            cond_id: vec![BTreeMap::new(); tau_count],
            data_exprs: InternTable::new(),
            data_id: vec![vec![0usize; d_count]; tau_count],
            nat_exprs: InternTable::new(),
            nat_id: vec![vec![0usize; n_count]; tau_count],
            set_add_exprs: InternTable::new(),
            set_add_id: vec![vec![0usize; s_count]; tau_count],
            set_other_exprs: InternTable::new(),
            set_other_id: vec![vec![0usize; s_count]; tau_count],
        }
    }

    fn lower_tau_action(
        &mut self,
        scope: &mut LowerScope<'_, '_>,
        a_idx: usize,
        analysis: &ConfluenceAnalysis,
        part: &ActionPartition,
        tags: &SlotLayoutTags,
        mono: &mut MonoTables,
    ) -> Option<()> {
        let g_e = try_subst_locals(&analysis.tau_guard_exprs[a_idx], &part.fixed)?;
        let gfid = scope.lower_form_ir(&g_e, false)?;
        let g_str = scope.render_form_committed(gfid)?;
        self.guard_id[a_idx] = self.guard_forms.intern(gfid, g_str);

        self.mono_guard[a_idx] = lower_mono_guard(scope, &analysis.tau_mono_guards[a_idx], &part.fixed, tags, mono)?;

        for (&cid, ce) in &analysis.tau_cond_exprs[a_idx] {
            let c_e = try_subst_locals(ce, &part.fixed)?;
            let cfid = scope.lower_form_ir(&c_e, false)?;
            let c_str = scope.render_form_committed(cfid)?;
            self.cond_id[a_idx].insert(cid, self.cond_forms.intern(cfid, c_str));
        }
        for (j, slot) in self.data_id[a_idx].iter_mut().enumerate() {
            if analysis.actions[a_idx].writes_data(j) {
                let rhs = analysis.tau_data_exprs[a_idx][j].as_ref()?;
                let d_e = try_subst_locals(rhs, &part.fixed)?;
                let deid = scope.lower_expr_ir(&d_e, false)?;
                let d_str = scope.render_expr_committed(deid)?;
                *slot = self.data_exprs.intern(deid, d_str);
            }
        }
        for (k, slot) in self.nat_id[a_idx].iter_mut().enumerate() {
            if analysis.actions[a_idx].writes_nat(k) && analysis.tau_nat_ops[a_idx][k] == TauNatOp::Other {
                let rhs = analysis.tau_nat_exprs[a_idx][k].as_ref()?;
                let n_e = try_subst_locals(rhs, &part.fixed)?;
                let neid = scope.lower_expr_ir(&n_e, false)?;
                let n_str = scope.render_expr_committed(neid)?;
                *slot = self.nat_exprs.intern(neid, n_str);
            }
        }
        let si = &analysis.set_infos[a_idx];
        for l in 0..analysis.layout.set_count {
            match si.set_ops[l] {
                SetOp::Keep => {}
                SetOp::Union => {
                    let rhs = analysis.tau_set_add_exprs[a_idx][l].as_ref()?;
                    let s_e = try_subst_locals(rhs, &part.fixed)?;
                    let seid = scope.lower_expr_ir(&s_e, false)?;
                    let s_str = scope.render_expr_committed(seid)?;
                    self.set_add_id[a_idx][l] = self.set_add_exprs.intern(seid, s_str);
                }
                SetOp::Other => {
                    let rhs = analysis.tau_set_other_exprs[a_idx][l].as_ref()?;
                    let s_e = try_subst_locals(rhs, &part.fixed)?;
                    let seid = scope.lower_expr_ir(&s_e, false)?;
                    let s_str = scope.render_expr_committed(seid)?;
                    self.set_other_id[a_idx][l] = self.set_other_exprs.intern(seid, s_str);
                }
            }
        }
        Some(())
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_composed_model(
    ctx: &mut LowerCtx<'_>,
    analysis: &ConfluenceAnalysis,
    norm_actions: &[NormalizedAction],
    partitions: &[ActionPartition],
    init_norm: &Expr,
    norm_spec: CheckSpec<'_>,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> Option<ComposedModel> {
    let layout = &analysis.layout;
    let act_count = analysis.actions.len();
    let tau_count = analysis.tau_original_indices.len();

    let tags = build_slot_layout_tags(ctx, analysis, groups, all_keys, var_layouts)?;

    let init_id = ctx.lower_form_ir(init_norm, false)?;
    let init_form = (init_id, ctx.render_form_committed(init_id)?);
    let obs_id = equiv_sym::lower_form_conj_ir(ctx, &analysis.obs.plain_exprs, false)?;
    let obs_form = (obs_id, ctx.render_form_committed(obs_id)?);
    let init_obs_id = equiv_sym::lower_form_conj_ir(ctx, norm_spec.init_props, false)?;
    let init_obs_form = (init_obs_id, ctx.render_form_committed(init_obs_id)?);
    let constraint_id = equiv_sym::lower_form_conj_ir(ctx, norm_spec.constraints, false)?;
    let constraint_form = (constraint_id, ctx.render_form_committed(constraint_id)?);
    let action_constraint_id = equiv_sym::lower_form_conj_ir(ctx, norm_spec.action_constraints, true)?;
    let action_constraint_form = (action_constraint_id, ctx.render_form_committed(action_constraint_id)?);
    let action_obs_id = equiv_sym::lower_form_conj_ir(ctx, norm_spec.action_props, true)?;
    let action_obs_form = (action_obs_id, ctx.render_form_committed(action_obs_id)?);

    let (obs_set_elem_id, obs_set_elem_forms) = lower_obs_set_elem_table(ctx, analysis, &tags, all_keys)?;

    let mut act_forms = InternTable::new();
    let mut act_form_id = vec![0usize; act_count];
    let mut act_witness_arity = vec![0usize; act_count];
    let mut act_witness_sorts: Vec<Vec<SortTy>> = vec![Vec::new(); act_count];
    let mut act_mono_guard = vec![SymMonoGuardDesc::Truth; act_count];

    let mut tau = TauTables::new(tau_count, layout.data_count, layout.nat_count, layout.set_count);
    let mut mono = MonoTables::new();

    let mut act_info: Vec<Option<KeyTag>> = vec![None; act_count];
    let mut act_fam_ids: HashMap<(bool, usize, usize, Vec<usize>, Option<usize>, SymMonoGuardDesc), usize> = HashMap::new();

    for (a_idx, &orig_idx) in analysis.action_order.iter().enumerate() {
        let part = &partitions[orig_idx];
        let si = &analysis.set_infos[a_idx];
        let is_tau = a_idx < tau_count;
        let _ = norm_actions[orig_idx];

        act_witness_arity[a_idx] = si.witness_locals.len();
        act_witness_sorts[a_idx] = si.witness_locals.iter().map(|&(_, slot, _)| tags.set_elem_sorts[slot].clone()).collect();

        ctx.with_scope(|scope| {
            // 1. Push moved action keys in reverse (`part.moved[0]` at De Bruijn index `witness_arity`).
            for &(lid, (gi, _)) in part.moved.iter().rev() {
                scope.bind_sym_key(lid, gi);
            }
            // 2. Push hoisted non-tau witness locals in reverse (`witness_locals[0]` at De Bruijn index `0`),
            // matching `pushList (envOfKeys (actKeys a)) w.2` in `ConfluenceSymCertificate.lean`.
            let mut action_fixed = part.fixed.clone();
            for (lid, _, set_e) in si.witness_locals.iter().rev() {
                action_fixed.remove(lid);
                let set_s = try_subst_locals(set_e, &part.fixed)?;
                scope.bind_local(*lid, Some(&set_s));
            }

            let act_e = try_subst_locals(&si.stripped_action_expr, &action_fixed)?;
            let fid = scope.lower_form_ir(&act_e, true)?;
            let f_str = scope.render_form_committed(fid)?;
            act_form_id[a_idx] = act_forms.intern(fid, f_str);

            act_mono_guard[a_idx] = lower_mono_guard(scope, &si.mono_guard, &action_fixed, &tags, &mut mono)?;

            if is_tau {
                tau.lower_tau_action(scope, a_idx, analysis, part, &tags, &mut mono)?;
            }
            Some(())
        })?;

        if !part.moved.is_empty() {
            let ks: Vec<SymKey> = part.moved.iter().map(|&(_, sk)| sk).collect();
            let sorts: Vec<usize> = ks.iter().map(|&(g, _)| g).collect();
            let tg = is_tau.then(|| tau.guard_id[a_idx]);
            let mg_shape = act_mono_guard[a_idx].fam_shape(&tags.set_info);
            let fam_key = (is_tau, act_witness_arity[a_idx], act_form_id[a_idx], sorts, tg, mg_shape);
            let next_fam = act_fam_ids.len();
            let fam = *act_fam_ids.entry(fam_key).or_insert(next_fam);
            act_info[a_idx] = Some((fam, ks));
        }
    }

    Some(ComposedModel {
        phase_info: tags.phase_info,
        data_info: tags.data_info,
        nat_info: tags.nat_info,
        set_info: tags.set_info,
        act_info,
        var_layout: tags.var_layout,
        phase_atom_id: tags.phase_atom_id,
        set_elem_sorts: tags.set_elem_sorts,
        init_form,
        obs_form,
        init_obs_form,
        constraint_form,
        action_constraint_form,
        action_obs_form,
        act_witness_arity,
        act_witness_sorts,
        act_form_id,
        act_forms,
        act_mono_guard,
        tau_guard_id: tau.guard_id,
        tau_guard_forms: tau.guard_forms,
        tau_mono_guard: tau.mono_guard,
        tau_cond_id: tau.cond_id,
        tau_cond_forms: tau.cond_forms,
        tau_data_id: tau.data_id,
        tau_data_exprs: tau.data_exprs,
        tau_nat_id: tau.nat_id,
        tau_nat_exprs: tau.nat_exprs,
        tau_set_add_id: tau.set_add_id,
        tau_set_add_exprs: tau.set_add_exprs,
        tau_set_other_id: tau.set_other_id,
        tau_set_other_exprs: tau.set_other_exprs,
        mono_exprs: mono.exprs,
        mono_forms: mono.forms,
        mono_set_preds: mono.set_preds,
        obs_set_elem_id,
        obs_set_elem_forms,
    })
}
