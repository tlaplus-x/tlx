//! Inductive fixed-record prefix-tree schemas, retention trees, coordinate
//! paths, `VIEW` builders/parsers, and `DOMAIN` rewriting shared across
//! `Erasure`, `ErasedEquiv`, `DerivedState`, and sequential compositions.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, visit, Program};

use super::super::super::{peel_projection_spine, ProjectionPolicy, ScalarsetLayout};

pub(in crate::optimize::phase) const MAX_SCHEMA_FIELDS: usize = 64;
pub(in crate::optimize::phase) const MAX_RECORD_DEPTH: usize = 8;

/// Field-name path from a record root outward (e.g. `["a", "x"]` for `v.a.x`).
/// An empty `FieldPath` denotes the whole variable `v`.
pub(in crate::optimize::phase) type FieldPath = Vec<Arc<str>>;

/// Format `v` or `v.a.b` deterministically from a state-variable name and path.
pub(in crate::optimize::phase) fn format_field_path(var_name: &str, path: &[Arc<str>]) -> String {
    if path.is_empty() {
        var_name.to_string()
    } else {
        let mut out = String::from(var_name);
        for seg in path {
            out.push('.');
            out.push_str(seg);
        }
        out
    }
}

/// Build the nested `ExprKind::Field` projection `v.p_1...p_k` (or `Var(v)` when
/// `path` is empty).
pub(in crate::optimize::phase) fn build_path_expr(var: VarId, path: &[Arc<str>], span: Span) -> Expr {
    let mut cur = Expr::new(ExprKind::Var(var), span);
    for seg in path {
        cur = Expr::new(ExprKind::Field { record: cur, field: seg.clone() }, span);
    }
    cur
}

/// Inductive fixed-schema prefix tree for a state variable (or nested sub-record)
/// proven to maintain an invariant record shape across all `Init` and `Next`
/// branches.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum RecordSchema {
    /// Atomic/opaque leaf value (scalar, set, sequence, map, or non-fixed record).
    Leaf,
    /// Fixed-domain record with non-empty deterministic sorted field map.
    Record(BTreeMap<Arc<str>, RecordSchema>),
}

impl RecordSchema {
    pub(in crate::optimize::phase) fn is_record(&self) -> bool {
        matches!(self, Self::Record(_))
    }

    pub(in crate::optimize::phase) fn leaf_count(&self) -> usize {
        match self {
            Self::Leaf => 1,
            Self::Record(fs) => fs.values().map(Self::leaf_count).sum(),
        }
    }

    pub(in crate::optimize::phase) fn direct_fields(&self) -> Option<&BTreeMap<Arc<str>, RecordSchema>> {
        match self {
            Self::Leaf => None,
            Self::Record(fs) => Some(fs),
        }
    }

    pub(in crate::optimize::phase) fn direct_field_names(&self) -> BTreeSet<Arc<str>> {
        match self {
            Self::Leaf => BTreeSet::new(),
            Self::Record(fs) => fs.keys().cloned().collect(),
        }
    }

    pub(in crate::optimize::phase) fn get_path(&self, path: &[Arc<str>]) -> Option<&RecordSchema> {
        let mut cur = self;
        for seg in path {
            let Self::Record(fs) = cur else { return None };
            cur = fs.get(seg)?;
        }
        Some(cur)
    }

    pub(in crate::optimize::phase) fn leaf_paths(&self) -> Vec<FieldPath> {
        let mut out = Vec::new();
        let mut cur = Vec::new();
        self.collect_leaf_paths(&mut cur, &mut out);
        out
    }

    fn collect_leaf_paths(&self, cur: &mut FieldPath, out: &mut Vec<FieldPath>) {
        match self {
            Self::Leaf => out.push(cur.clone()),
            Self::Record(fs) => {
                for (k, child) in fs {
                    cur.push(k.clone());
                    child.collect_leaf_paths(cur, out);
                    cur.pop();
                }
            }
        }
    }

    /// True iff every concrete value conforming to `self` also conforms to
    /// `coarser` (same keys at every `Record` node of `coarser`, while `Leaf`
    /// in `coarser` matches any subtree in `self`).
    pub(in crate::optimize::phase) fn refines(&self, coarser: &Self) -> bool {
        match (self, coarser) {
            (_, Self::Leaf) => true,
            (Self::Record(a), Self::Record(b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|((ka, va), (kb, vb))| ka == kb && va.refines(vb))
            }
            (Self::Leaf, Self::Record(_)) => false,
        }
    }

    /// Semilattice meet of two schemas: retains a `Record` node iff both sides
    /// have the exact same key set, recursively meeting children; otherwise
    /// coarsens to `Leaf`.
    pub(in crate::optimize::phase) fn meet(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Record(a), Self::Record(b)) if a.len() == b.len() && a.keys().eq(b.keys()) => {
                let merged = a.iter().map(|(k, va)| (k.clone(), va.meet(&b[k]))).collect();
                Self::Record(merged)
            }
            _ => Self::Leaf,
        }
    }

    /// Coarsen any `Record` node whose own keys intersect `avoid` to `Leaf`,
    /// preserving outer fixed-schema nodes whose field names are unmoved.
    pub(in crate::optimize::phase) fn coarsen_avoiding_keys(&self, avoid: &BTreeSet<Arc<str>>) -> Self {
        if avoid.is_empty() {
            return self.clone();
        }
        match self {
            Self::Leaf => Self::Leaf,
            Self::Record(fs) => {
                if fs.keys().any(|k| avoid.contains(k)) {
                    return Self::Leaf;
                }
                let children = fs.iter().map(|(k, v)| (k.clone(), v.coarsen_avoiding_keys(avoid))).collect();
                Self::Record(children)
            }
        }
    }

    /// True iff any record key anywhere in this schema tree satisfies `pred`.
    pub(in crate::optimize::phase) fn mentions_any_field_name(&self, pred: &impl Fn(&str) -> bool) -> bool {
        match self {
            Self::Leaf => false,
            Self::Record(fs) => fs.iter().any(|(k, v)| pred(k) || v.mentions_any_field_name(pred)),
        }
    }

    /// Deterministically coarsen the deepest `Record` subtrees to `Leaf` until
    /// `self.leaf_count() <= max_leaves` (returning `Leaf` if even the root has
    /// more than `max_leaves` fields).
    pub(in crate::optimize::phase) fn fit_leaf_budget(&self, max_leaves: usize) -> Self {
        let mut cur = self.clone();
        while cur.leaf_count() > max_leaves {
            let mut deepest: Option<(usize, FieldPath)> = None;
            let mut path = Vec::new();
            cur.find_deepest_record(&mut path, &mut deepest);
            let Some((_, target)) = deepest else {
                return Self::Leaf;
            };
            if target.is_empty() {
                return Self::Leaf;
            }
            cur.coarsen_path_to_leaf(&target);
        }
        cur
    }

    fn find_deepest_record(&self, cur: &mut FieldPath, best: &mut Option<(usize, FieldPath)>) {
        if let Self::Record(fs) = self {
            let d = cur.len();
            if best.as_ref().is_none_or(|(bd, bp)| d > *bd || (d == *bd && cur.as_slice() > bp.as_slice())) {
                *best = Some((d, cur.clone()));
            }
            for (k, child) in fs {
                cur.push(k.clone());
                child.find_deepest_record(cur, best);
                cur.pop();
            }
        }
    }

    pub(in crate::optimize::phase) fn coarsen_path_to_leaf(&mut self, path: &[Arc<str>]) -> bool {
        if path.is_empty() {
            let changed = !matches!(self, Self::Leaf);
            *self = Self::Leaf;
            return changed;
        }
        let Self::Record(fs) = self else { return false };
        let Some(child) = fs.get_mut(&path[0]) else { return false };
        child.coarsen_path_to_leaf(&path[1..])
    }
}

/// Deterministic prefix tree partitioning every leaf of an inductively fixed
/// record schema into retained (`live = true`) and erased (`live = false`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum RetentionTree {
    Leaf { live: bool },
    Record(BTreeMap<Arc<str>, RetentionTree>),
}

impl RetentionTree {
    pub(in crate::optimize::phase) fn all_live(schema: &RecordSchema) -> Self {
        Self::from_schema_with(schema, &|_| true)
    }

    pub(in crate::optimize::phase) fn all_dead(schema: &RecordSchema) -> Self {
        Self::from_schema_with(schema, &|_| false)
    }

    pub(in crate::optimize::phase) fn from_schema_with(schema: &RecordSchema, is_live: &impl Fn(&[Arc<str>]) -> bool) -> Self {
        let mut cur = Vec::new();
        Self::from_schema_rec(schema, &mut cur, is_live)
    }

    fn from_schema_rec(schema: &RecordSchema, cur: &mut FieldPath, is_live: &impl Fn(&[Arc<str>]) -> bool) -> Self {
        match schema {
            RecordSchema::Leaf => Self::Leaf { live: is_live(cur) },
            RecordSchema::Record(fs) => {
                let mut children = BTreeMap::new();
                for (k, child) in fs {
                    cur.push(k.clone());
                    let sub = Self::from_schema_rec(child, cur, is_live);
                    cur.pop();
                    children.insert(k.clone(), sub);
                }
                Self::Record(children)
            }
        }
    }

    pub(in crate::optimize::phase) fn has_live(&self) -> bool {
        match self {
            Self::Leaf { live } => *live,
            Self::Record(fs) => fs.values().any(Self::has_live),
        }
    }

    pub(in crate::optimize::phase) fn has_dead(&self) -> bool {
        match self {
            Self::Leaf { live } => !*live,
            Self::Record(fs) => fs.values().any(Self::has_dead),
        }
    }

    pub(in crate::optimize::phase) fn schema(&self) -> RecordSchema {
        match self {
            Self::Leaf { .. } => RecordSchema::Leaf,
            Self::Record(fs) => RecordSchema::Record(fs.iter().map(|(k, v)| (k.clone(), v.schema())).collect()),
        }
    }

    pub(in crate::optimize::phase) fn get_path(&self, path: &[Arc<str>]) -> Option<&Self> {
        let mut cur = self;
        for seg in path {
            let Self::Record(fs) = cur else { return None };
            cur = fs.get(seg)?;
        }
        Some(cur)
    }

    /// True iff `path` reaches a subtree containing at least one dead leaf
    /// (or fails closed when `path` is unknown).
    pub(in crate::optimize::phase) fn subtree_has_dead(&self, path: &[Arc<str>]) -> bool {
        self.get_path(path).is_none_or(Self::has_dead)
    }

    pub(in crate::optimize::phase) fn live_leaves(&self) -> Vec<FieldPath> {
        let mut out = Vec::new();
        let mut cur = Vec::new();
        self.collect_leaves(true, &mut cur, &mut out);
        out
    }

    pub(in crate::optimize::phase) fn dead_leaves(&self) -> Vec<FieldPath> {
        let mut out = Vec::new();
        let mut cur = Vec::new();
        self.collect_leaves(false, &mut cur, &mut out);
        out
    }

    pub(in crate::optimize::phase) fn dead_leaf_count(&self) -> usize {
        match self {
            Self::Leaf { live } => usize::from(!*live),
            Self::Record(fs) => fs.values().map(Self::dead_leaf_count).sum(),
        }
    }

    fn collect_leaves(&self, want_live: bool, cur: &mut FieldPath, out: &mut Vec<FieldPath>) {
        match self {
            Self::Leaf { live } => {
                if *live == want_live {
                    out.push(cur.clone());
                }
            }
            Self::Record(fs) => {
                for (k, child) in fs {
                    cur.push(k.clone());
                    child.collect_leaves(want_live, cur, out);
                    cur.pop();
                }
            }
        }
    }
}

/// A single erased coordinate: either a whole state variable or one dead leaf
/// path of a variable proven to maintain an inductive nested fixed record schema.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum HiddenSlot {
    WholeVar(VarId),
    RecordLeaf(VarId, FieldPath),
}

/// Fixed-schema partial record erasure plan for one state variable `var`,
/// backed by one deterministic prefix tree (`tree`) of known schema and
/// retained/erased leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) struct PartialRecordPlan {
    pub(in crate::optimize::phase) var: VarId,
    /// Inductive schema partitioned into retained (`live = true`) and erased
    /// (`live = false`) leaves. Invariant: `tree.has_live() && tree.has_dead()`.
    pub(in crate::optimize::phase) tree: RetentionTree,
}

impl PartialRecordPlan {
    pub(in crate::optimize::phase) fn schema(&self) -> RecordSchema {
        self.tree.schema()
    }

    pub(in crate::optimize::phase) fn live_leaves(&self) -> Vec<FieldPath> {
        self.tree.live_leaves()
    }

    pub(in crate::optimize::phase) fn dead_leaves(&self) -> Vec<FieldPath> {
        self.tree.dead_leaves()
    }

    pub(in crate::optimize::phase) fn dead_leaf_count(&self) -> usize {
        self.tree.dead_leaf_count()
    }

    pub(in crate::optimize::phase) fn subtree_has_dead(&self, path: &[Arc<str>]) -> bool {
        self.tree.subtree_has_dead(path)
    }
}

/// Read coordinate in the unified whole-variable + nested fixed-schema-record
/// liveness graph. A prefix `(var, path)` (with empty `path` representing the
/// whole variable) marks every leaf under that prefix live.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) struct ReadCoord {
    pub(in crate::optimize::phase) var: VarId,
    pub(in crate::optimize::phase) path: FieldPath,
}

impl ReadCoord {
    pub(in crate::optimize::phase) fn whole(var: VarId) -> Self {
        Self { var, path: Vec::new() }
    }

    pub(in crate::optimize::phase) fn field(var: VarId, field: Arc<str>) -> Self {
        Self { var, path: vec![field] }
    }

    pub(in crate::optimize::phase) fn path(var: VarId, path: FieldPath) -> Self {
        Self { var, path }
    }

    pub(in crate::optimize::phase) fn is_whole(&self) -> bool {
        self.path.is_empty()
    }
}

fn extract_var_field_path_with_policy(e: &Expr, policy: ProjectionPolicy) -> Option<(VarId, FieldPath, bool)> {
    let path = peel_projection_spine(e, policy)?;
    if path.steps.is_empty() {
        return None;
    }
    let mut fields = Vec::with_capacity(path.steps.len());
    for step in &path.steps {
        fields.push(step.field_or_str_key()?.clone());
    }
    Some((path.root, fields, path.root_primed))
}

/// Extract `(var, path)` if `e` is an unprimed nested field/string-key read
/// `v.a.b` / `v["a"]["b"]` of depth `1..=MAX_RECORD_DEPTH`.
pub(in crate::optimize::phase) fn extract_var_field_path(e: &Expr) -> Option<(VarId, FieldPath)> {
    let (v, fields, _) = extract_var_field_path_with_policy(e, ProjectionPolicy::strict_unprimed(MAX_RECORD_DEPTH))?;
    Some((v, fields))
}

/// Check if `e` is an unprimed nested field/string-key read matching `(var, path)`.
pub(in crate::optimize::phase) fn is_var_field_path_read(e: &Expr, var: Option<VarId>, path: &[Arc<str>]) -> bool {
    let Some(v) = var else { return false };
    if path.is_empty() {
        return matches!(&*e.kind, ExprKind::Var(u) if *u == v);
    }
    extract_var_field_path_with_policy(e, ProjectionPolicy::strict_unprimed(path.len()))
        .is_some_and(|(u, fields, _)| u == v && fields.as_slice() == path)
}

/// Check if `e` is `v.field` or `v["field"]` for the given state variable `v`.
pub(in crate::optimize::phase) fn is_var_field_read(e: &Expr, var: Option<VarId>, field: &str) -> bool {
    let Some(v) = var else { return false };
    extract_var_field_path_with_policy(e, ProjectionPolicy::strict_unprimed(1))
        .is_some_and(|(u, fields, _)| u == v && fields.len() == 1 && &*fields[0] == field)
}

/// Check if `e` is `v'.field` or `v'["field"]` (single prime on the root variable)
/// for the given state variable `v`.
pub(in crate::optimize::phase) fn is_primed_var_field_read(e: &Expr, var: VarId, field: &str) -> bool {
    extract_var_field_path_with_policy(e, ProjectionPolicy::strict_allow_root_prime(1))
        .is_some_and(|(u, fields, primed)| primed && u == var && fields.len() == 1 && &*fields[0] == field)
}

/// Extract `(var, field)` if `e` is `v.field` or `v["field"]` (unprimed, depth 1).
pub(in crate::optimize::phase) fn extract_var_field_read(e: &Expr) -> Option<(VarId, Arc<str>)> {
    let (v, mut fields, _) = extract_var_field_path_with_policy(e, ProjectionPolicy::strict_unprimed(1))?;
    (fields.len() == 1).then(|| (v, fields.pop().unwrap()))
}

/// Resolve `arg` inside `DOMAIN arg` to `(var, path, is_primed, child_fields)`
/// when `arg` denotes an interior fixed-schema `Record` node (including `v`,
/// `v'`, `v.a`, `v'.a`, `(v.a)'`, `v["a"]`) without double primes or wrappers.
///
/// Single owner shared by `collect_reads` and `rewrite_record_domains` (`CODE-08`).
pub(in crate::optimize::phase) fn resolve_schema_domain_target<'a>(
    arg: &Expr,
    schemas: &'a BTreeMap<VarId, RecordSchema>,
    in_prime: bool,
) -> Option<(VarId, FieldPath, bool, &'a BTreeMap<Arc<str>, RecordSchema>)> {
    let (inner, outer_primed) = match &*arg.kind {
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => {
            if in_prime {
                return None;
            }
            (&args[0], true)
        }
        _ => (arg, false),
    };
    let policy = if in_prime || outer_primed {
        ProjectionPolicy::strict_unprimed(MAX_RECORD_DEPTH)
    } else {
        ProjectionPolicy::strict_allow_root_prime(MAX_RECORD_DEPTH)
    };
    let path = peel_projection_spine(inner, policy)?;
    let mut fields = Vec::with_capacity(path.steps.len());
    for step in &path.steps {
        fields.push(step.field_or_str_key()?.clone());
    }
    let schema = schemas.get(&path.root)?;
    let RecordSchema::Record(child_map) = schema.get_path(&fields)? else {
        return None;
    };
    let is_primed = in_prime || outer_primed || path.root_primed;
    Some((path.root, fields, is_primed, child_map))
}

/// Build the projected `VIEW` expression for a variable (or sub-record at
/// `prefix`) retaining only live leaves/subtrees of `tree`.
pub(in crate::optimize::phase) fn build_projected_record_expr(var: VarId, prefix: &[Arc<str>], tree: &RetentionTree, span: Span) -> Expr {
    if !tree.has_dead() {
        return build_path_expr(var, prefix, span);
    }
    let RetentionTree::Record(children) = tree else {
        return build_path_expr(var, prefix, span);
    };
    let mut entries = Vec::new();
    let mut child_path = prefix.to_vec();
    for (k, child) in children {
        if !child.has_live() {
            continue;
        }
        child_path.push(k.clone());
        let val = build_projected_record_expr(var, &child_path, child, span);
        child_path.pop();
        entries.push((k.clone(), val));
    }
    Expr::new(ExprKind::Record(entries), span)
}

/// Parsed shape of one narrowed fixed-schema record component inside an erasure `VIEW`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParsedRecordView {
    /// Whole subtree retained verbatim (e.g. `v.b` at path `["b"]`).
    RetainSubtree,
    /// Narrowed record constructor retaining only the listed child fields.
    Record(BTreeMap<Arc<str>, ParsedRecordView>),
}

impl ParsedRecordView {
    /// Match this parsed `VIEW` tree against a discovered inductive `schema`,
    /// returning the exact [`RetentionTree`] or `None` if any field is unknown
    /// or retains a non-record leaf as a record.
    pub(in crate::optimize::phase) fn to_retention_tree(&self, schema: &RecordSchema) -> Option<RetentionTree> {
        match (self, schema) {
            (Self::RetainSubtree, s) => Some(RetentionTree::all_live(s)),
            (Self::Record(vmap), RecordSchema::Record(smap)) => {
                if vmap.is_empty() || !vmap.keys().all(|k| smap.contains_key(k)) {
                    return None;
                }
                let mut children = BTreeMap::new();
                for (k, s_child) in smap {
                    let child_tree = if let Some(v_child) = vmap.get(k) {
                        v_child.to_retention_tree(s_child)?
                    } else {
                        RetentionTree::all_dead(s_child)
                    };
                    children.insert(k.clone(), child_tree);
                }
                Some(RetentionTree::Record(children))
            }
            (Self::Record(_), RecordSchema::Leaf) => None,
        }
    }
}

/// Parsed shape of a `VIEW` emitted by `unobserved-state-projection` (supporting
/// whole-variable erasure and nested partial fixed-schema record-leaf erasure).
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct ParsedErasedView {
    /// Ordered retained state variables (including partially erased record vars).
    pub(in crate::optimize::phase) retained_vars: Vec<VarId>,
    /// Whole omitted state variables.
    pub(in crate::optimize::phase) omitted_vars: Vec<VarId>,
    /// For each partially erased record variable `v`, the exact parsed retained
    /// prefix tree in the `VIEW`'s nested record constructor.
    pub(in crate::optimize::phase) partial_views: BTreeMap<VarId, ParsedRecordView>,
}

fn parse_record_view_node(
    node: &Expr,
    prefix: &mut FieldPath,
    rec_var: &mut Option<VarId>,
    num_vars: usize,
    depth: usize,
) -> Option<ParsedRecordView> {
    if depth > MAX_RECORD_DEPTH {
        return None;
    }
    match &*node.kind {
        ExprKind::Record(fs) if !fs.is_empty() && fs.len() <= MAX_SCHEMA_FIELDS => {
            let mut children = BTreeMap::new();
            for (fname, fval) in fs {
                if children.contains_key(fname) {
                    return None;
                }
                prefix.push(fname.clone());
                let child = parse_record_view_node(fval, prefix, rec_var, num_vars, depth + 1)?;
                prefix.pop();
                children.insert(fname.clone(), child);
            }
            Some(ParsedRecordView::Record(children))
        }
        _ => {
            let (v, read_path) = extract_var_field_path(node)?;
            if read_path.as_slice() != prefix.as_slice() || v.idx() >= num_vars {
                return None;
            }
            match *rec_var {
                None => *rec_var = Some(v),
                Some(prev) if prev != v => return None,
                _ => {}
            }
            Some(ParsedRecordView::RetainSubtree)
        }
    }
}

/// Parse one narrowed (possibly nested) fixed-schema record component inside a
/// `VIEW` tuple (e.g. `[a |-> [live |-> v.a.live], keep |-> v.keep]`),
/// enforcing depth (`<= MAX_RECORD_DEPTH`), width (`<= MAX_SCHEMA_FIELDS`),
/// unique keys, prefix-path matching via `peel_projection_spine`, and
/// single-source variable identity.
pub fn parse_projected_record_view_item(item: &Expr, num_vars: usize) -> Option<(VarId, ParsedRecordView)> {
    let ExprKind::Record(fs) = &*item.kind else { return None };
    if fs.is_empty() {
        return None;
    }
    let mut rec_var: Option<VarId> = None;
    let mut prefix = Vec::new();
    let parsed = parse_record_view_node(item, &mut prefix, &mut rec_var, num_vars, 0)?;
    Some((rec_var?, parsed))
}

/// Parse an erasure `VIEW` tuple whose components are either `Var(v)` or a
/// narrowed (possibly nested) field-projection record
/// `[a |-> [live |-> v.a.live], keep |-> v.keep]`.
pub(in crate::optimize::phase) fn parse_erased_view(program: &Program, view: &Expr) -> Option<ParsedErasedView> {
    let ExprKind::Tuple(items) = &*view.kind else { return None };
    let mut retained_vars = Vec::with_capacity(items.len());
    let mut partial_views = BTreeMap::new();
    for item in items {
        match &*item.kind {
            ExprKind::Var(v) => {
                if v.idx() >= program.vars.len() || retained_vars.contains(v) {
                    return None;
                }
                retained_vars.push(*v);
            }
            ExprKind::Record(_) => {
                let (v, parsed) = parse_projected_record_view_item(item, program.vars.len())?;
                if retained_vars.contains(&v) {
                    return None;
                }
                retained_vars.push(v);
                partial_views.insert(v, parsed);
            }
            _ => return None,
        }
    }
    let omitted_vars: Vec<VarId> = (0..program.vars.len()).map(|i| VarId(i as u32)).filter(|v| !retained_vars.contains(v)).collect();
    if omitted_vars.is_empty() && partial_views.is_empty() {
        return None;
    }
    Some(ParsedErasedView { retained_vars, omitted_vars, partial_views })
}

/// Rewrite `DOMAIN v`, `DOMAIN v'`, `DOMAIN v.a`, `DOMAIN v'.a`, `DOMAIN (v.a)'`
/// for any interior fixed-schema record node in `schemas` into its explicit
/// constant string set `{"f_1", ...}` so retained expressions depend solely on
/// retained coordinates and schema literals.
pub(in crate::optimize::phase) fn rewrite_record_domains(e: &Expr, schemas: &BTreeMap<VarId, RecordSchema>) -> Expr {
    if schemas.is_empty() {
        return e.clone();
    }
    if let ExprKind::Builtin { op: B::Domain, args } = &*e.kind {
        if let [arg] = args.as_slice() {
            if let Some((_, _, _, child_map)) = resolve_schema_domain_target(arg, schemas, false) {
                let elems = child_map.keys().map(|f| Expr::new(ExprKind::Str(f.clone()), e.span)).collect();
                return Expr::new(ExprKind::SetEnum(elems), e.span);
            }
        }
    }
    let mut out = Expr::new((*e.kind).clone(), e.span);
    visit::children_mut(&mut out, &mut |c| *c = rewrite_record_domains(c, schemas));
    out
}

/// Recursively narrow a `tlx-sema` [`ScalarsetLayout`] according to a
/// [`RetentionTree`] for `ErasedEquiv` `Int`-scalarset composition.
pub(in crate::optimize::phase) fn narrow_sema_scalarset_layout(lay: &ScalarsetLayout, tree: &RetentionTree) -> ScalarsetLayout {
    match (lay, tree) {
        (ScalarsetLayout::Record(fields), RetentionTree::Record(children)) => {
            let kept: BTreeMap<Arc<str>, ScalarsetLayout> = fields
                .iter()
                .filter_map(|(f, l)| {
                    let child = children.get(f)?;
                    child.has_live().then(|| (f.clone(), narrow_sema_scalarset_layout(l, child)))
                })
                .collect();
            if kept.values().any(ScalarsetLayout::has_int_key) {
                ScalarsetLayout::Record(kept)
            } else {
                ScalarsetLayout::Plain
            }
        }
        _ => lay.clone(),
    }
}
