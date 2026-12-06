//! Structural schema inference for keyed functional-dependency `CHOOSE` symmetry.
//!
//! Infers 1D–3D keyed map shapes, heterogeneous message-set record variants,
//! constant pools, and functional-dependency key/value/provenance layouts
//! directly from normalized `Init`/`Next`/observation HIR with zero hardcoded
//! benchmark field names or sentinel literals.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, visit, Program};
use tlx_front::cfg::Config;

use super::super::super::{
    const_eval::{eval_const_exact_set, EvalCtx},
    domain::{self, Atom, Domain, Domains},
    sym_groups::{group_mask_exact, independent, GroupInfo, GroupMask},
    variable, Branch, CheckSpec,
};
use super::super::domain_infer::exact_k_subset_family;

/// Canonical key-free constant value used in `constData` / `constVal` tables.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum ConstAtom {
    Int(i128),
    Str(Arc<str>),
    Bool(bool),
}

impl ConstAtom {
    pub(super) fn label(&self) -> String {
        match self {
            Self::Int(n) => n.to_string(),
            Self::Str(s) => format!("\"{s}\""),
            Self::Bool(b) => b.to_string(),
        }
    }
}

/// Interned tables of distinct key-free data constants and value constants.
#[derive(Clone, Debug, Default)]
pub(super) struct ConstPool {
    pub(super) datas: Vec<ConstAtom>,
    data_idx: HashMap<ConstAtom, usize>,
    pub(super) vals: Vec<ConstAtom>,
    val_idx: HashMap<ConstAtom, usize>,
}

impl ConstPool {
    pub(super) fn intern_data(&mut self, a: ConstAtom) -> usize {
        if let Some(&i) = self.data_idx.get(&a) {
            return i;
        }
        let i = self.datas.len();
        self.datas.push(a.clone());
        self.data_idx.insert(a, i);
        i
    }

    pub(super) fn intern_val(&mut self, a: ConstAtom) -> usize {
        if let Some(&i) = self.val_idx.get(&a) {
            return i;
        }
        let i = self.vals.len();
        self.vals.push(a.clone());
        self.val_idx.insert(a, i);
        i
    }
}

/// Entry layout for a 1D–3D keyed state map.
#[derive(Clone, Debug)]
pub(super) enum MapEntrySchema {
    /// Scalar (or non-record) entry: the entire entry is `trackedVal`; `trackedData = []`.
    Scalar,
    /// Record entry with tracked data field(s), tracked value field, and optional extra metadata fields.
    Record { tracked_data_fields: Vec<Arc<str>>, tracked_val_field: Option<Arc<str>> },
}

/// Layout of a single record variant (tag) inside a message set.
#[derive(Clone, Debug)]
pub(super) struct MsgVariantSchema {
    pub(super) tag_id: usize,
    pub(super) tag_val: Option<ConstAtom>,
    pub(super) all_fields: Vec<Arc<str>>,
    /// Symmetric-key fields placed in `fdKey.1` (ordered).
    pub(super) fd_sym_fields: Vec<(Arc<str>, GroupMask)>,
    /// Remaining symmetric-key fields placed in `extraKeys` (ordered).
    pub(super) extra_sym_fields: Vec<(Arc<str>, GroupMask)>,
    /// Key-free fields placed in `fdKey.2` (ordered).
    pub(super) fd_data_fields: Vec<Arc<str>>,
    /// Key-free field projected by `CHOOSE` / tracked as `.val` (if any).
    pub(super) val_field: Option<Arc<str>>,
    /// Remaining key-free fields stored in `meta_`.
    pub(super) meta_fields: Vec<Arc<str>>,
}

impl MsgVariantSchema {
    pub(super) fn fd_sym_index(&self, field: &str) -> Option<usize> {
        self.fd_sym_fields.iter().position(|(f, _)| f.as_ref() == field)
    }

    pub(super) fn extra_sym_index(&self, field: &str) -> Option<usize> {
        self.extra_sym_fields.iter().position(|(f, _)| f.as_ref() == field)
    }

    pub(super) fn fd_data_index(&self, field: &str) -> Option<usize> {
        self.fd_data_fields.iter().position(|f| f.as_ref() == field)
    }

    pub(super) fn is_val_field(&self, field: &str) -> bool {
        self.val_field.as_deref() == Some(field)
    }

    pub(super) fn sym_field_mask(&self, field: &str) -> Option<GroupMask> {
        self.fd_sym_fields.iter().chain(self.extra_sym_fields.iter()).find(|(f, _)| f.as_ref() == field).map(|(_, m)| *m)
    }

    /// Whether `fields` has the exact set of field names of this variant (no missing,
    /// extra, or duplicate field names).
    pub(super) fn has_exact_fields<T>(&self, fields: &[(Arc<str>, T)]) -> bool {
        if fields.len() != self.all_fields.len() {
            return false;
        }
        let names: BTreeSet<&str> = fields.iter().map(|(k, _)| k.as_ref()).collect();
        names.len() == self.all_fields.len() && self.all_fields.iter().all(|f| names.contains(f.as_ref()))
    }
}

/// Schema of a message-set state variable.
#[derive(Clone, Debug)]
pub(super) struct MsgSetSchema {
    pub(super) var: VarId,
    pub(super) msg_id: usize,
    pub(super) tag_field: Option<Arc<str>>,
    pub(super) variants: Vec<MsgVariantSchema>,
}

impl MsgSetSchema {
    pub(super) fn variant_by_tag(&self, tag: Option<&ConstAtom>) -> Option<&MsgVariantSchema> {
        self.variants.iter().find(|v| v.tag_val.as_ref() == tag)
    }

    pub(super) fn variant_for_record(&self, fields: &[(Arc<str>, Expr)]) -> Option<&MsgVariantSchema> {
        let variant = if let Some(tf) = &self.tag_field {
            let tv = fields.iter().find(|(f, _)| f == tf).and_then(|(_, e)| extract_const_atom(e))?;
            self.variant_by_tag(Some(&tv))?
        } else if self.variants.len() == 1 {
            &self.variants[0]
        } else {
            return None;
        };
        variant.has_exact_fields(fields).then_some(variant)
    }
}

/// Schema of a 1D–3D keyed map state variable.
#[derive(Clone, Debug)]
pub(super) struct KeyedMapSchema {
    pub(super) var: VarId,
    pub(super) map_id: usize,
    pub(super) key_masks: Vec<GroupMask>,
    pub(super) entry: MapEntrySchema,
}

#[derive(Clone, Debug)]
pub(super) enum FdVarKind {
    Core,
    KeyedMap(usize),
    MsgSet(usize),
}

/// Inferred schema for the entire model.
#[derive(Clone, Debug)]
pub(super) struct FdSchema {
    pub(super) vars: Vec<FdVarKind>,
    pub(super) maps: Vec<KeyedMapSchema>,
    pub(super) msg_sets: Vec<MsgSetSchema>,
}

impl FdSchema {
    pub(super) fn map_for_var(&self, var: VarId) -> Option<&KeyedMapSchema> {
        match self.vars.get(var.idx())? {
            FdVarKind::KeyedMap(id) => Some(&self.maps[*id]),
            _ => None,
        }
    }

    pub(super) fn msg_set_for_var(&self, var: VarId) -> Option<&MsgSetSchema> {
        match self.vars.get(var.idx())? {
            FdVarKind::MsgSet(id) => Some(&self.msg_sets[*id]),
            _ => None,
        }
    }
}

/// Extract a constant integer, string, or boolean literal (including unary minus on integers).
pub(super) fn extract_const_atom(e: &Expr) -> Option<ConstAtom> {
    match &*e.kind {
        ExprKind::Num(n) => Some(ConstAtom::Int(*n)),
        ExprKind::Builtin { op: B::Neg, args } if args.len() == 1 => {
            if let ExprKind::Num(n) = &*args[0].kind {
                return n.checked_neg().map(ConstAtom::Int);
            }
            None
        }
        ExprKind::Str(s) => Some(ConstAtom::Str(s.clone())),
        ExprKind::Bool(b) => Some(ConstAtom::Bool(*b)),
        _ => None,
    }
}

/// Extract a small finite key-free constant set from an HIR expression (e.g. `Ballot`, `{0, 1}`,
/// `{"prepared", "aborted"}`, `Ballot \ {0}`, `Ballot \cup {-1}`) via the shared `Domains::exact_set`
/// evaluator (`const_eval::eval_const_exact_set`).
pub(super) fn extract_const_atom_set(domains: &Domains, e: &Expr) -> Option<Vec<ConstAtom>> {
    let atoms = eval_const_exact_set(EvalCtx::new(domains, None), e, &BTreeMap::new())?;
    if atoms.len() > 64 {
        return None;
    }
    atoms
        .into_iter()
        .map(|a| match a {
            Atom::Num(n) => Some(ConstAtom::Int(n)),
            Atom::Str(s) => Some(ConstAtom::Str(s)),
            Atom::Bool(b) => Some(ConstAtom::Bool(b)),
            Atom::Model(_) => None,
        })
        .collect()
}

/// Extract a chained function application `v[k1][k2]...[kd]` (1D–3D) returning `(var, index_exprs)`.
pub(super) fn match_chained_var_app(e: &Expr) -> Option<(VarId, Vec<&Expr>)> {
    let mut indices = Vec::new();
    let mut cur = e;
    while let ExprKind::FnApp { func, args } = &*cur.kind {
        if args.len() != 1 {
            return None;
        }
        indices.push(&args[0]);
        cur = func;
    }
    if indices.is_empty() || indices.len() > 3 {
        return None;
    }
    let var = variable(cur, false)?;
    indices.reverse();
    Some((var, indices))
}

/// Match `v' = v \cup {rec}` (or `{rec} \cup v`), returning `(var, rec_expr)`.
pub(super) fn match_msg_insert(term: &Expr) -> Option<(VarId, &Expr)> {
    let ExprKind::Builtin { op: B::Eq, args } = &*term.kind else {
        return None;
    };
    let [lhs, rhs] = args.as_slice() else { return None };
    let (var, cup_expr) = if let Some(v) = variable(lhs, true) {
        (v, rhs)
    } else if let Some(v) = variable(rhs, true) {
        (v, lhs)
    } else {
        return None;
    };
    let ExprKind::Builtin { op: B::Cup, args: cargs } = &*cup_expr.kind else {
        return None;
    };
    let [a, b] = cargs.as_slice() else { return None };
    if variable(a, false) == Some(var) {
        if let ExprKind::SetEnum(es) = &*b.kind {
            if let [rec] = es.as_slice() {
                return Some((var, rec));
            }
        }
    }
    if variable(b, false) == Some(var) {
        if let ExprKind::SetEnum(es) = &*a.kind {
            if let [rec] = es.as_slice() {
                return Some((var, rec));
            }
        }
    }
    None
}

/// Match a `CHOOSE` site `(CHOOSE m \in mset : pred(m)).val_field` inside any expression.
#[derive(Clone, Debug)]
struct ChooseSiteInfo {
    msg_var: VarId,
    tag_val: Option<ConstAtom>,
    val_field: Arc<str>,
    pinned_fields: BTreeSet<Arc<str>>,
}

/// Analyze state variables, message variants, and FD key/value layouts from the normalized model.
#[allow(clippy::too_many_arguments)]
pub(super) fn analyze_schema(
    program: &Program,
    cfg: &Config,
    domains: &Domains,
    groups: &[GroupInfo],
    all_keys: &BTreeSet<Atom>,
    init_branches: &[Branch],
    steps: &[Branch],
    norm_spec: CheckSpec<'_>,
) -> Option<FdSchema> {
    let num_vars = program.vars.len();
    let mut vars = vec![FdVarKind::Core; num_vars];
    let mut maps = Vec::new();
    let mut msg_sets = Vec::new();
    let mut used_groups: GroupMask = 0;

    // 1. Classify each variable into Core, KeyedMap (1D-3D), or MsgSet.
    for (vi, var_slot) in vars.iter_mut().enumerate().take(num_vars) {
        let var = VarId(vi as u32);
        if is_msg_set_var(var, init_branches, steps) {
            let msg_id = msg_sets.len();
            *var_slot = FdVarKind::MsgSet(msg_id);
            msg_sets.push(MsgSetSchema { var, msg_id, tag_field: None, variants: Vec::new() });
            continue;
        }
        let dom = &domains.vars[vi];
        if independent(dom, all_keys) {
            *var_slot = FdVarKind::Core;
            continue;
        }
        let (key_masks, payload_dom) = peel_keyed_map_domain(dom, groups, all_keys)?;
        if key_masks.is_empty() || key_masks.len() > 3 {
            return None;
        }
        for &m in &key_masks {
            used_groups |= m;
        }
        let entry = match payload_dom {
            Domain::Record(fs) => {
                if fs.keys().any(|name| all_keys.contains(&Atom::Str(name.clone()))) {
                    return None;
                }
                MapEntrySchema::Record { tracked_data_fields: Vec::new(), tracked_val_field: None }
            }
            _ => MapEntrySchema::Scalar,
        };
        let map_id = maps.len();
        *var_slot = FdVarKind::KeyedMap(map_id);
        maps.push(KeyedMapSchema { var, map_id, key_masks, entry });
    }

    if msg_sets.is_empty() {
        return None;
    }

    // 2. For every MsgSet, inspect all inserted record literals to infer tag field, variants, and sym fields.
    for ms in &mut msg_sets {
        infer_msg_set_variants(program, cfg, domains, groups, all_keys, steps, ms, &mut used_groups)?;
    }

    // 3. Collect all projected CHOOSE sites `(CHOOSE m \in mset : pred).field` across Next and CheckSpec.
    let mut choose_sites = Vec::new();
    for sb in steps {
        for t in &sb.terms {
            collect_choose_sites(t, &msg_sets, &mut choose_sites);
        }
    }
    for e in norm_spec.all_exprs() {
        collect_choose_sites(e, &msg_sets, &mut choose_sites);
    }
    if choose_sites.is_empty() {
        return None;
    }

    // 4. Refine FD key/value/provenance layouts on msg_sets and maps from CHOOSE sites + Next dataflow.
    refine_fd_layouts(steps, &choose_sites, &mut maps, &mut msg_sets)?;

    let all_mask: GroupMask = (1u16 << groups.len()) - 1;
    if used_groups != all_mask {
        return None;
    }
    Some(FdSchema { vars, maps, msg_sets })
}

fn peel_keyed_map_domain<'a>(mut dom: &'a Domain, groups: &[GroupInfo], all_keys: &BTreeSet<Atom>) -> Option<(Vec<GroupMask>, &'a Domain)> {
    let mut masks = Vec::new();
    while let Domain::Function(ks, payload) = dom {
        if !domain::compatible(ks) {
            return None;
        }
        let (mask, fixed) = group_mask_exact(groups, ks)?;
        if mask == 0 || !fixed.is_empty() {
            return None;
        }
        masks.push(mask);
        dom = payload;
        if masks.len() > 3 {
            return None;
        }
    }
    if !independent(dom, all_keys) {
        return None;
    }
    Some((masks, dom))
}

fn is_msg_set_var(var: VarId, init_branches: &[Branch], steps: &[Branch]) -> bool {
    if init_branches.is_empty() {
        return false;
    }
    // Every Init branch must initialize `var = {}`.
    let init_empty = init_branches.iter().all(|ib| {
        ib.terms.iter().any(|t| {
            let ExprKind::Builtin { op: B::Eq, args } = &*t.kind else {
                return false;
            };
            let [a, b] = args.as_slice() else { return false };
            (variable(a, false) == Some(var) && matches!(&*b.kind, ExprKind::SetEnum(es) if es.is_empty()))
                || (variable(b, false) == Some(var) && matches!(&*a.kind, ExprKind::SetEnum(es) if es.is_empty()))
        })
    });
    if !init_empty {
        return false;
    }
    // At least one Next branch must insert a record literal `var' = var \cup {[...]}`.
    steps.iter().any(|sb| {
        sb.terms.iter().any(|t| matches!(match_msg_insert(t), Some((v, rec)) if v == var && matches!(&*rec.kind, ExprKind::Record(_))))
    })
}

/// Infer group masks for branch-bound locals (`\E rm \in RM`, `\E acc \in Acceptor`, `\E MS \in Majority`).
pub(super) fn infer_branch_local_masks(
    program: &Program,
    cfg: &Config,
    domains: &Domains,
    groups: &[GroupInfo],
    all_keys: &BTreeSet<Atom>,
    bounds: &[Bound],
) -> HashMap<LocalId, GroupMask> {
    let mut out = HashMap::new();
    for b in bounds {
        let BoundVars::Many(vs) = &b.vars else { continue };
        if let Some(mask) = expr_group_mask(domains, groups, all_keys, &b.set) {
            for &v in vs {
                out.insert(v, mask);
            }
        } else if exact_k_subset_family(program, cfg, &b.set, groups).is_some() {
            // Subset binder; elements have the subset's group mask (handled separately).
        }
    }
    out
}

pub(super) fn expr_group_mask(domains: &Domains, groups: &[GroupInfo], all_keys: &BTreeSet<Atom>, set_expr: &Expr) -> Option<GroupMask> {
    let atoms = eval_const_exact_set(EvalCtx::new(domains, None), set_expr, &BTreeMap::new())?;
    if atoms.is_empty() || !atoms.iter().all(|a| all_keys.contains(a)) || !domain::compatible(&atoms) {
        return None;
    }
    let (mask, fixed) = group_mask_exact(groups, &atoms)?;
    if mask == 0 || !fixed.is_empty() {
        return None;
    }
    Some(mask)
}

struct InsertedRec<'a> {
    fields: &'a [(Arc<str>, Expr)],
    local_masks: HashMap<LocalId, GroupMask>,
    msg_binders: HashMap<LocalId, VarId>,
}

#[allow(clippy::too_many_arguments)]
fn infer_msg_set_variants(
    program: &Program,
    cfg: &Config,
    domains: &Domains,
    groups: &[GroupInfo],
    all_keys: &BTreeSet<Atom>,
    steps: &[Branch],
    ms: &mut MsgSetSchema,
    used_groups: &mut GroupMask,
) -> Option<()> {
    let mut inserts: Vec<InsertedRec<'_>> = Vec::new();
    for sb in steps {
        let local_masks = infer_branch_local_masks(program, cfg, domains, groups, all_keys, &sb.bounds);
        let mut msg_binders = HashMap::new();
        for b in &sb.bounds {
            if let BoundVars::Many(vs) = &b.vars {
                if variable(&b.set, false) == Some(ms.var) {
                    for &v in vs {
                        msg_binders.insert(v, ms.var);
                    }
                }
            }
        }
        for t in &sb.terms {
            if let Some((v, rec)) = match_msg_insert(t) {
                if v == ms.var {
                    let ExprKind::Record(fields) = &*rec.kind else {
                        return None;
                    };
                    if fields.iter().any(|(name, _)| all_keys.contains(&Atom::Str(name.clone()))) {
                        return None;
                    }
                    inserts.push(InsertedRec { fields, local_masks: local_masks.clone(), msg_binders: msg_binders.clone() });
                }
            }
        }
    }
    if inserts.is_empty() {
        return None;
    }

    let tag_field = infer_tag_field(&inserts);
    ms.tag_field = tag_field.clone();

    // Group inserts by tag value (or None when single-variant).
    let mut by_tag: BTreeMap<Option<ConstAtom>, Vec<&InsertedRec<'_>>> = BTreeMap::new();
    for ins in &inserts {
        let tv = tag_field.as_ref().and_then(|tf| ins.fields.iter().find(|(f, _)| f == tf).and_then(|(_, e)| extract_const_atom(e)));
        by_tag.entry(tv).or_default().push(ins);
    }

    let field_masks = infer_sym_field_masks(&by_tag, tag_field.as_ref())?;

    // Build initial MsgVariantSchema for each tag (all sym fields initially in `fd_sym_fields`,
    // all key-free fields initially in `fd_data_fields`; refined in step 4).
    let mut variants = Vec::new();
    for (tag_id, (tv, group)) in by_tag.into_iter().enumerate() {
        let first_fields: BTreeSet<Arc<str>> = group[0].fields.iter().map(|(f, _)| f.clone()).collect();
        if !group.iter().all(|ins| ins.fields.iter().map(|(f, _)| f.clone()).collect::<BTreeSet<_>>() == first_fields) {
            return None;
        }
        let all_fields: Vec<Arc<str>> = first_fields.into_iter().collect();
        let mut fd_sym_fields = Vec::new();
        let mut fd_data_fields = Vec::new();
        for f in &all_fields {
            if tag_field.as_ref() == Some(f) {
                continue;
            }
            if let Some(&m) = field_masks.get(&(tv.clone(), f.clone())) {
                *used_groups |= m;
                fd_sym_fields.push((f.clone(), m));
            } else {
                fd_data_fields.push(f.clone());
            }
        }
        variants.push(MsgVariantSchema {
            tag_id,
            tag_val: tv,
            all_fields,
            fd_sym_fields,
            extra_sym_fields: Vec::new(),
            fd_data_fields,
            val_field: None,
            meta_fields: Vec::new(),
        });
    }
    ms.variants = variants;
    Some(())
}

/// Choose a discriminant tag field if every inserted record shares a field that
/// is always a constant literal with at least 2 distinct values.
fn infer_tag_field(inserts: &[InsertedRec<'_>]) -> Option<Arc<str>> {
    let common_fields: BTreeSet<Arc<str>> = inserts
        .iter()
        .map(|ins| ins.fields.iter().map(|(f, _)| f.clone()).collect::<BTreeSet<_>>())
        .reduce(|a, b| a.intersection(&b).cloned().collect())
        .unwrap_or_default();

    let mut best_tag: Option<(Arc<str>, usize)> = None;
    for f in &common_fields {
        let mut vals = BTreeSet::new();
        let mut all_const = true;
        for ins in inserts {
            if let Some(ca) = ins.fields.iter().find(|(k, _)| k == f).and_then(|(_, e)| extract_const_atom(e)) {
                vals.insert(ca);
            } else {
                all_const = false;
                break;
            }
        }
        if all_const && vals.len() >= 2 && best_tag.as_ref().is_none_or(|(_, n)| vals.len() > *n) {
            best_tag = Some((f.clone(), vals.len()));
        }
    }
    best_tag.map(|(f, _)| f)
}

/// Fixed-point inference of symmetric-key field masks across message variants.
fn infer_sym_field_masks(
    by_tag: &BTreeMap<Option<ConstAtom>, Vec<&InsertedRec<'_>>>,
    tag_field: Option<&Arc<str>>,
) -> Option<BTreeMap<(Option<ConstAtom>, Arc<str>), GroupMask>> {
    let mut field_masks: BTreeMap<(Option<ConstAtom>, Arc<str>), GroupMask> = BTreeMap::new();
    for _ in 0..4 {
        let mut changed = false;
        for (tv, group) in by_tag {
            for ins in group {
                for (fname, expr) in ins.fields {
                    if tag_field == Some(fname) {
                        continue;
                    }
                    let mask_opt = match &*expr.kind {
                        ExprKind::Local(l) => ins.local_masks.get(l).copied(),
                        ExprKind::Field { record, field } => match &*record.kind {
                            ExprKind::Local(ml) if ins.msg_binders.contains_key(ml) => {
                                field_masks.iter().find(|((_, f), _)| f == field).map(|(_, &m)| m)
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(m) = mask_opt {
                        let key = (tv.clone(), fname.clone());
                        if let Some(&prev) = field_masks.get(&key) {
                            if prev != m {
                                return None;
                            }
                        } else {
                            field_masks.insert(key, m);
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    Some(field_masks)
}

fn collect_choose_sites(e: &Expr, msg_sets: &[MsgSetSchema], out: &mut Vec<ChooseSiteInfo>) {
    if let ExprKind::Field { record, field } = &*e.kind {
        if let ExprKind::Choose { vars: BoundVars::Many(vs), set: Some(cset), body } = &*record.kind {
            if let [m_local] = vs.as_slice() {
                if let Some((msg_var, filter_pred_opt, filter_local_opt)) = unwrap_msg_set_filter(cset, msg_sets) {
                    let ms = msg_sets.iter().find(|s| s.var == msg_var).unwrap();
                    let mut pinned = BTreeSet::new();
                    let mut tag_val = None;
                    if let (Some(fp), Some(fl)) = (filter_pred_opt, filter_local_opt) {
                        collect_pinned_fields(fp, fl, ms.tag_field.as_deref(), &mut tag_val, &mut pinned);
                    }
                    collect_pinned_fields(body, *m_local, ms.tag_field.as_deref(), &mut tag_val, &mut pinned);
                    out.push(ChooseSiteInfo { msg_var, tag_val, val_field: field.clone(), pinned_fields: pinned });
                }
            }
        }
    }
    visit::children(e, &mut |c| collect_choose_sites(c, msg_sets, out));
}

fn unwrap_msg_set_filter<'a>(e: &'a Expr, msg_sets: &[MsgSetSchema]) -> Option<(VarId, Option<&'a Expr>, Option<LocalId>)> {
    match &*e.kind {
        ExprKind::SetFilter { bound, pred } => {
            let BoundVars::Many(vs) = &bound.vars else { return None };
            let [fl] = vs.as_slice() else { return None };
            let v = variable(&bound.set, false)?;
            msg_sets.iter().any(|ms| ms.var == v).then_some((v, Some(pred), Some(*fl)))
        }
        _ => {
            let v = variable(e, false)?;
            msg_sets.iter().any(|ms| ms.var == v).then_some((v, None, None))
        }
    }
}

fn collect_pinned_fields(
    e: &Expr,
    m_local: LocalId,
    tag_field: Option<&str>,
    tag_val: &mut Option<ConstAtom>,
    pinned: &mut BTreeSet<Arc<str>>,
) {
    match &*e.kind {
        ExprKind::And(es) => {
            for c in es {
                collect_pinned_fields(c, m_local, tag_field, tag_val, pinned);
            }
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                if let ExprKind::Field { record, field } = &*lhs.kind {
                    if matches!(&*record.kind, ExprKind::Local(l) if *l == m_local) {
                        if tag_field == Some(field.as_ref()) {
                            if let Some(ca) = extract_const_atom(rhs) {
                                *tag_val = Some(ca);
                            }
                        } else {
                            pinned.insert(field.clone());
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

/// Refine FD sym/data/val/meta field partitions on message variants and tracked fields on maps
/// by tracing backwards from each projected `CHOOSE` site through `Next` branches.
fn refine_fd_layouts(
    steps: &[Branch],
    choose_sites: &[ChooseSiteInfo],
    maps: &mut [KeyedMapSchema],
    msg_sets: &mut [MsgSetSchema],
) -> Option<()> {
    for site in choose_sites {
        let ms_idx = msg_sets.iter().position(|s| s.var == site.msg_var)?;
        let tag_field = msg_sets[ms_idx].tag_field.clone();
        let var_idx = msg_sets[ms_idx].variants.iter().position(|v| v.tag_val == site.tag_val)?;

        // Reject projecting a symmetric-key field (e.g. `.acc`) or non-existent field!
        if msg_sets[ms_idx].variants[var_idx].sym_field_mask(&site.val_field).is_some() {
            return None;
        }
        if !msg_sets[ms_idx].variants[var_idx].all_fields.contains(&site.val_field) {
            return None;
        }

        // Partition sym fields of the chosen variant into pinned (`fd_sym_fields`) vs `extra_sym_fields`.
        let chosen_sym_all: Vec<(Arc<str>, GroupMask)> = msg_sets[ms_idx].variants[var_idx]
            .fd_sym_fields
            .iter()
            .chain(msg_sets[ms_idx].variants[var_idx].extra_sym_fields.iter())
            .cloned()
            .collect();
        let mut chosen_fd_sym = Vec::new();
        let mut chosen_extra_sym = Vec::new();
        for (f, m) in chosen_sym_all {
            if site.pinned_fields.contains(&f) {
                chosen_fd_sym.push((f, m));
            } else {
                chosen_extra_sym.push((f, m));
            }
        }

        let prov_map_match = find_prov_map_match(steps, site, tag_field.as_ref(), maps);

        // Partition chosen variant's key-free fields into `fd_data_fields`, `val_field`, `meta_fields`.
        let chosen_fd_data: Vec<Arc<str>> = if let Some((map_idx, msg_df, map_vf, map_df)) = prov_map_match {
            if let MapEntrySchema::Record { tracked_data_fields, tracked_val_field, .. } = &mut maps[map_idx].entry {
                *tracked_data_fields = map_df.clone();
                *tracked_val_field = Some(map_vf.clone());
            }
            // Trace writes to `maps[map_idx]` from bound messages to configure the source variant too!
            configure_source_variant_from_map(steps, &maps[map_idx], &map_df, &map_vf, &mut msg_sets[ms_idx]);
            msg_df
        } else {
            // Direct CHOOSE on a source or message-copied variant: all pinned key-free fields (excluding tag & val) are FD data keys.
            msg_sets[ms_idx].variants[var_idx]
                .all_fields
                .iter()
                .filter(|f| {
                    tag_field.as_ref() != Some(*f)
                        && *f != &site.val_field
                        && msg_sets[ms_idx].variants[var_idx].sym_field_mask(f).is_none()
                        && site.pinned_fields.contains(*f)
                })
                .cloned()
                .collect()
        };

        let v = &mut msg_sets[ms_idx].variants[var_idx];
        let meta_fields: Vec<Arc<str>> = v
            .all_fields
            .iter()
            .filter(|f| {
                tag_field.as_ref() != Some(*f)
                    && *f != &site.val_field
                    && !chosen_fd_data.contains(*f)
                    && !chosen_fd_sym.iter().any(|(sf, _)| sf == *f)
                    && !chosen_extra_sym.iter().any(|(sf, _)| sf == *f)
            })
            .cloned()
            .collect();
        v.fd_sym_fields = chosen_fd_sym.clone();
        v.extra_sym_fields = chosen_extra_sym;
        v.fd_data_fields = chosen_fd_data.clone();
        v.val_field = Some(site.val_field.clone());
        v.meta_fields = meta_fields;

        // If this variant is populated by copying from another message variant (`FromMsg`),
        // propagate its FD key/value layout back to the source variant(s) as well.
        configure_source_variant_from_msg(steps, &site.tag_val, &chosen_fd_sym, &chosen_fd_data, &site.val_field, &mut msg_sets[ms_idx]);
    }

    assign_choice_val_fields(steps, msg_sets);
    Some(())
}

fn find_prov_map_match(
    steps: &[Branch],
    site: &ChooseSiteInfo,
    tag_field: Option<&Arc<str>>,
    maps: &[KeyedMapSchema],
) -> Option<(usize, Vec<Arc<str>>, Arc<str>, Vec<Arc<str>>)> {
    let mut prov_map_match = None;
    for sb in steps {
        for t in &sb.terms {
            let Some((mv, rec)) = match_msg_insert(t) else { continue };
            if mv != site.msg_var {
                continue;
            }
            let ExprKind::Record(fields) = &*rec.kind else { continue };
            let tv = tag_field.and_then(|tf| fields.iter().find(|(f, _)| f == tf).and_then(|(_, e)| extract_const_atom(e)));
            if tv != site.tag_val {
                continue;
            }
            let Some((_, val_expr)) = fields.iter().find(|(f, _)| f == &site.val_field) else {
                continue;
            };
            if let ExprKind::Field { record: map_app, field: map_val_field } = &*val_expr.kind {
                if let Some((map_var, map_indices)) = match_chained_var_app(map_app) {
                    if let Some(map_idx) = maps.iter().position(|m| m.var == map_var) {
                        let mut msg_data_fields = Vec::new();
                        let mut map_data_fields = Vec::new();
                        for (fname, fexpr) in fields {
                            if fname == &site.val_field || tag_field == Some(fname) || !site.pinned_fields.contains(fname) {
                                continue;
                            }
                            if let ExprKind::Field { record: app2, field: df } = &*fexpr.kind {
                                if let Some((mv2, idxs2)) = match_chained_var_app(app2) {
                                    if mv2 == map_var && idxs2.len() == map_indices.len() {
                                        msg_data_fields.push(fname.clone());
                                        map_data_fields.push(df.clone());
                                    }
                                }
                            }
                        }
                        prov_map_match = Some((map_idx, msg_data_fields, map_val_field.clone(), map_data_fields));
                    }
                }
            }
        }
    }
    prov_map_match
}

/// Designate any single key-free field carrying a `CHOOSE` expression as `val_field`
/// and finalize `meta_fields` on variants not directly targeted by a `CHOOSE`.
fn assign_choice_val_fields(steps: &[Branch], msg_sets: &mut [MsgSetSchema]) {
    for ms in msg_sets.iter_mut() {
        let tf = ms.tag_field.clone();
        for v in &mut ms.variants {
            if v.val_field.is_none() {
                let mut choose_field: Option<Arc<str>> = None;
                let mut ambiguous = false;
                for sb in steps {
                    for t in &sb.terms {
                        let Some((mv, rec)) = match_msg_insert(t) else { continue };
                        if mv != ms.var {
                            continue;
                        }
                        let ExprKind::Record(fields) = &*rec.kind else { continue };
                        let tv = tf
                            .as_ref()
                            .and_then(|tf_name| fields.iter().find(|(f, _)| f == tf_name).and_then(|(_, e)| extract_const_atom(e)));
                        if tv != v.tag_val {
                            continue;
                        }
                        for (fname, fexpr) in fields {
                            if tf.as_ref() == Some(fname) || v.sym_field_mask(fname).is_some() {
                                continue;
                            }
                            if super::super::domain_infer::expr_has_choose(fexpr) {
                                if let Some(prev) = &choose_field {
                                    if prev != fname {
                                        ambiguous = true;
                                    }
                                } else {
                                    choose_field = Some(fname.clone());
                                }
                            }
                        }
                    }
                }
                if !ambiguous {
                    if let Some(cf) = choose_field {
                        v.fd_data_fields.retain(|f| f != &cf);
                        v.val_field = Some(cf);
                    }
                }
            }
            if v.val_field.is_none() || v.meta_fields.is_empty() {
                v.meta_fields = v
                    .all_fields
                    .iter()
                    .filter(|f| {
                        tf.as_ref() != Some(*f)
                            && v.val_field.as_ref() != Some(*f)
                            && !v.fd_data_fields.contains(*f)
                            && !v.fd_sym_fields.iter().any(|(sf, _)| sf == *f)
                            && !v.extra_sym_fields.iter().any(|(sf, _)| sf == *f)
                    })
                    .cloned()
                    .collect();
            }
        }
    }
}

fn configure_source_variant_from_msg(
    steps: &[Branch],
    dst_tag: &Option<ConstAtom>,
    dst_fd_sym: &[(Arc<str>, GroupMask)],
    dst_fd_data: &[Arc<str>],
    dst_val_field: &Arc<str>,
    ms: &mut MsgSetSchema,
) {
    let tf = ms.tag_field.clone();
    for sb in steps {
        let mut msg_locals = BTreeSet::new();
        for b in &sb.bounds {
            if let BoundVars::Many(vs) = &b.vars {
                if variable(&b.set, false) == Some(ms.var) {
                    msg_locals.extend(vs.iter().copied());
                }
            }
        }
        if msg_locals.is_empty() {
            continue;
        }
        for t in &sb.terms {
            let Some((mv, rec)) = match_msg_insert(t) else { continue };
            if mv != ms.var {
                continue;
            }
            let ExprKind::Record(fields) = &*rec.kind else { continue };
            let tv = tf.as_ref().and_then(|tf_name| fields.iter().find(|(f, _)| f == tf_name).and_then(|(_, e)| extract_const_atom(e)));
            if &tv != dst_tag {
                continue;
            }
            let Some((_, val_e)) = fields.iter().find(|(f, _)| f == dst_val_field) else { continue };
            let ExprKind::Field { record, field: src_vf } = &*val_e.kind else { continue };
            let ExprKind::Local(ml) = &*record.kind else { continue };
            if !msg_locals.contains(ml) {
                continue;
            }
            let mut src_sym = Vec::with_capacity(dst_fd_sym.len());
            let mut sym_ok = true;
            for (sf, mask) in dst_fd_sym {
                let Some((_, fe)) = fields.iter().find(|(f, _)| f == sf) else {
                    sym_ok = false;
                    break;
                };
                if let ExprKind::Field { record: r2, field: src_sf } = &*fe.kind {
                    if matches!(&*r2.kind, ExprKind::Local(l2) if l2 == ml) {
                        src_sym.push((src_sf.clone(), *mask));
                        continue;
                    }
                }
                sym_ok = false;
                break;
            }
            if !sym_ok {
                continue;
            }
            let mut src_data = Vec::with_capacity(dst_fd_data.len());
            let mut data_ok = true;
            for df in dst_fd_data {
                let Some((_, fe)) = fields.iter().find(|(f, _)| f == df) else {
                    data_ok = false;
                    break;
                };
                if let ExprKind::Field { record: r2, field: src_df } = &*fe.kind {
                    if matches!(&*r2.kind, ExprKind::Local(l2) if l2 == ml) {
                        src_data.push(src_df.clone());
                        continue;
                    }
                }
                data_ok = false;
                break;
            }
            if !data_ok {
                continue;
            }
            let mut src_tag = None;
            for gt in &sb.terms {
                collect_pinned_fields(gt, *ml, tf.as_deref(), &mut src_tag, &mut BTreeSet::new());
            }
            if src_tag == *dst_tag {
                continue;
            }
            if let Some(v) = ms.variants.iter_mut().find(|v| v.tag_val == src_tag) {
                let all_sym: Vec<(Arc<str>, GroupMask)> = v.fd_sym_fields.iter().chain(v.extra_sym_fields.iter()).cloned().collect();
                let ex_sym: Vec<(Arc<str>, GroupMask)> =
                    all_sym.into_iter().filter(|(sf, _)| !src_sym.iter().any(|(s2, _)| s2 == sf)).collect();
                v.fd_sym_fields = src_sym;
                v.extra_sym_fields = ex_sym;
                v.fd_data_fields = src_data;
                v.val_field = Some(src_vf.clone());
                v.meta_fields = v
                    .all_fields
                    .iter()
                    .filter(|f| {
                        tf.as_ref() != Some(*f)
                            && v.val_field.as_ref() != Some(*f)
                            && !v.fd_data_fields.contains(*f)
                            && !v.fd_sym_fields.iter().any(|(sf, _)| sf == *f)
                            && !v.extra_sym_fields.iter().any(|(sf, _)| sf == *f)
                    })
                    .cloned()
                    .collect();
            }
        }
    }
}

fn configure_source_variant_from_map(
    steps: &[Branch],
    map: &KeyedMapSchema,
    map_data_fields: &[Arc<str>],
    map_val_field: &Arc<str>,
    ms: &mut MsgSetSchema,
) {
    let tf = ms.tag_field.clone();
    for sb in steps {
        let mut msg_locals = BTreeSet::new();
        for b in &sb.bounds {
            if let BoundVars::Many(vs) = &b.vars {
                if variable(&b.set, false) == Some(ms.var) {
                    msg_locals.extend(vs.iter().copied());
                }
            }
        }
        if msg_locals.is_empty() {
            continue;
        }
        // Look for `map' = [map EXCEPT ![k1]...[kd].df = m.src_df, ..., ![k1]...[kd].vf = m.src_vf]`.
        for t in &sb.terms {
            let ExprKind::Builtin { op: B::Eq, args } = &*t.kind else { continue };
            let [lhs, rhs] = args.as_slice() else { continue };
            let exc = if variable(lhs, true) == Some(map.var) {
                rhs
            } else if variable(rhs, true) == Some(map.var) {
                lhs
            } else {
                continue;
            };
            let ExprKind::Except { base, updates } = &*exc.kind else { continue };
            if variable(base, false) != Some(map.var) {
                continue;
            }
            let mut src_msg_local: Option<LocalId> = None;
            let mut src_val_field: Option<Arc<str>> = None;
            let mut src_data_map: HashMap<Arc<str>, Arc<str>> = HashMap::new();
            let mut src_sym_fields: BTreeSet<Arc<str>> = BTreeSet::new();

            for (path, value) in updates {
                if path.len() != map.key_masks.len() + 1 {
                    continue;
                }
                let ExceptKey::Field(target_field) = &path[map.key_masks.len()] else {
                    continue;
                };
                if let ExprKind::Field { record, field: src_f } = &*value.kind {
                    if let ExprKind::Local(ml) = &*record.kind {
                        if msg_locals.contains(ml) {
                            if target_field == map_val_field {
                                src_msg_local = Some(*ml);
                                src_val_field = Some(src_f.clone());
                            } else if map_data_fields.contains(target_field) {
                                src_data_map.insert(target_field.clone(), src_f.clone());
                            }
                            for step in &path[..map.key_masks.len()] {
                                if let ExceptKey::Index(idxs) = step {
                                    if let [idx_e] = idxs.as_slice() {
                                        if let ExprKind::Field { record: r2, field: sf } = &*idx_e.kind {
                                            if matches!(&*r2.kind, ExprKind::Local(l2) if l2 == ml) {
                                                src_sym_fields.insert(sf.clone());
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            let (Some(ml), Some(svf)) = (src_msg_local, src_val_field) else { continue };
            let mut ordered_src_data = Vec::new();
            for df in map_data_fields {
                if let Some(sdf) = src_data_map.get(df) {
                    ordered_src_data.push(sdf.clone());
                }
            }
            if ordered_src_data.len() != map_data_fields.len() {
                continue;
            }
            // Find the tag of `ml` from branch guard `ml.tag_field = tag_val`.
            let mut src_tag = None;
            for gt in &sb.terms {
                collect_pinned_fields(gt, ml, tf.as_deref(), &mut src_tag, &mut BTreeSet::new());
            }
            if let Some(v) = ms.variants.iter_mut().find(|v| v.tag_val == src_tag) {
                let all_sym: Vec<(Arc<str>, GroupMask)> = v.fd_sym_fields.iter().chain(v.extra_sym_fields.iter()).cloned().collect();
                let mut fd_sym = Vec::new();
                let mut ex_sym = Vec::new();
                for (sf, m) in all_sym {
                    if src_sym_fields.is_empty() || src_sym_fields.contains(&sf) {
                        fd_sym.push((sf, m));
                    } else {
                        ex_sym.push((sf, m));
                    }
                }
                v.fd_sym_fields = fd_sym;
                v.extra_sym_fields = ex_sym;
                v.fd_data_fields = ordered_src_data;
                v.val_field = Some(svf);
                v.meta_fields = v
                    .all_fields
                    .iter()
                    .filter(|f| {
                        tf.as_ref() != Some(*f)
                            && v.val_field.as_ref() != Some(*f)
                            && !v.fd_data_fields.contains(*f)
                            && !v.fd_sym_fields.iter().any(|(sf, _)| sf == *f)
                            && !v.extra_sym_fields.iter().any(|(sf, _)| sf == *f)
                    })
                    .cloned()
                    .collect();
            }
        }
    }
}
