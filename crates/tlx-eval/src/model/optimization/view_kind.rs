//! Canonical classification of a model's declared `.cfg` `VIEW` expression.
//!
//! Single policy owner (`ARCH-02`, `CODE-08`) over the recursive pure-tuple
//! variable resolver (`fold_tuple_view`), shared by state projections,
//! `tau-confluence-prioritization`, automatic symmetry, and compiled-tier view
//! planning.

use tlx_sema::hir::*;

use super::super::InterpModel;

/// Canonical classification of an [`InterpModel`]'s declared `.cfg` `VIEW`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ViewKind {
    /// No `VIEW` expression is installed.
    None,
    /// A (possibly nested) tuple of distinct unprimed state variables retaining
    /// every declared state variable exactly once (in any order). Proved a
    /// pure bijection on concrete states.
    IdentityTuple(Vec<VarId>),
    /// A (possibly nested) tuple of distinct unprimed state variables that
    /// omits at least one declared state variable.
    OmittingTuple(Vec<VarId>),
    /// Any other `VIEW`: computed or primed expressions, duplicate variables
    /// (including across nested groups), empty tuple, `.cfg` value overrides,
    /// parameterized/builtin/cyclic definitions, or exceeding resolution depth.
    Custom,
}

impl InterpModel {
    /// The maximum nesting of `VIEW` variable-group definitions resolved
    /// before the declared view fails closed.
    const VIEW_GROUP_RESOLUTION_LIMIT: usize = 64;

    /// Classify this model's current `VIEW` expression into [`ViewKind`].
    ///
    /// Reuses [`Self::tuple_view_vars`] so zero-arity variable-group helper
    /// definitions (`vars == <<serverVars, logVars>>`, `View == <<vars>>`)
    /// expand uniformly after `.cfg` `Def <- OtherDef` redirects while
    /// rejecting duplicates, empty tuples, value assignments, and computed
    /// subexpressions as [`ViewKind::Custom`].
    pub fn classify_view(&self) -> ViewKind {
        if self.view.is_none() {
            return ViewKind::None;
        }
        match self.tuple_view_vars() {
            Some(vars) if vars.len() == self.ip.prog.vars.len() => ViewKind::IdentityTuple(vars),
            Some(vars) => ViewKind::OmittingTuple(vars),
            None => ViewKind::Custom,
        }
    }

    /// Whether this model has a `VIEW` that is NOT a full-retention bijective
    /// identity tuple (`ViewKind::OmittingTuple` or `ViewKind::Custom`).
    ///
    /// In non-`-tlc` modes, `ViewKind::None` and `ViewKind::IdentityTuple` are
    /// semantically equivalent bijections on concrete states, whereas omitting
    /// and custom views must continue to fail closed for projections and
    /// `tau-confluence-prioritization`.
    pub fn has_non_identity_view(&self) -> bool {
        matches!(self.classify_view(), ViewKind::OmittingTuple(_) | ViewKind::Custom)
    }

    /// Flatten the declared cfg `VIEW` when it is exactly an unprimed state
    /// variable or a (possibly nested) tuple of distinct state variables, in
    /// the order the user wrote them. Zero-arity variable-group definitions
    /// (`serverVars == <<pc, log>>`, `View == <<serverVars, logVars>>`) expand
    /// recursively after `.cfg` `Def <- OtherDef` redirects. This is the single
    /// cfg-aware resolver: the certificate emitter is handed the retained list
    /// it returns, so eligibility and emission cannot disagree.
    ///
    /// Any other `VIEW` returns `None`, so automatic symmetry fails closed
    /// while the declared `VIEW` search stays exactly as it was: computed or
    /// primed subexpressions, repeated variables (including across groups),
    /// empty tuples, parameterized or function definitions, builtins, a
    /// definition assigned a `.cfg` value (`serverVars = <<1, 2>>`), and a
    /// definition-reference cycle.
    pub fn tuple_view_vars(&self) -> Option<Vec<VarId>> {
        let mut retained = Vec::new();
        let mut stack = Vec::new();
        self.fold_tuple_view(self.view.as_ref()?, &mut stack, 0, &mut |v| (!retained.contains(&v)).then(|| retained.push(v)), &mut |_| {
            Some(())
        })?;
        (!retained.is_empty()).then_some(retained)
    }

    /// Build the exact [`tlx_value::ScalarsetLayout`] matching the installed `VIEW` expression
    /// structure (preserving nested tuples, single-variable views, partial fixed-schema record
    /// projections `[f_1 |-> v.f_1, ...]`, and in-place `FieldSym`/`ThresholdSym` projections),
    /// using the same 0-ary pure-definition expansion as [`Self::tuple_view_vars`].
    pub fn view_scalarset_layout(&self, var_layouts: &[tlx_value::ScalarsetLayout]) -> Option<tlx_value::ScalarsetLayout> {
        let view = self.view.as_ref()?;
        if let Some(vl) = self.group.view_layout().or_else(|| self.projection_view_layout()) {
            return Some(vl.clone());
        }
        let mut stack = Vec::new();
        if let Some(layout) = self.fold_tuple_view(
            view,
            &mut stack,
            0,
            &mut |v| Some(var_layouts.get(v.idx()).cloned().unwrap_or(tlx_value::ScalarsetLayout::Plain)),
            &mut |parts| Some(tlx_value::ScalarsetLayout::Tuple(parts.into_boxed_slice()).normalize()),
        ) {
            return Some(layout);
        }
        if !self.has_automatic_projection() {
            return None;
        }
        let ExprKind::Tuple(items) = &*view.kind else {
            return None;
        };
        let mut parts = Vec::with_capacity(items.len());
        for (idx, item) in items.iter().enumerate() {
            match &*item.kind {
                ExprKind::Var(v) => {
                    parts.push(var_layouts.get(v.idx())?.clone());
                }
                ExprKind::Record(fs) if !fs.is_empty() => {
                    // Partial fixed-schema (possibly nested) record projection
                    // `[a |-> [live |-> v.a.live], keep |-> v.keep]`.
                    if let Some((v, tree)) = tlx_sema::optimize::parse_projected_record_view_item(item, var_layouts.len()) {
                        parts.push(narrow_value_scalarset_layout(var_layouts.get(v.idx())?, &tree));
                    } else if items.len() == var_layouts.len() {
                        parts.push(var_layouts[idx].clone());
                    } else {
                        return None;
                    }
                }
                _ => {
                    if let Some(v) = projected_item_source_var(item) {
                        parts.push(var_layouts.get(v.idx())?.clone());
                    } else if items.len() == var_layouts.len() {
                        // In-place projection (`FieldSym`, `ThresholdSym`) preserves variable slot order.
                        parts.push(var_layouts[idx].clone());
                    } else {
                        return None;
                    }
                }
            }
        }
        Some(tlx_value::ScalarsetLayout::Tuple(parts.into_boxed_slice()).normalize())
    }

    /// Single cfg-aware recursive resolver for pure tuple-of-variables `VIEW`
    /// expressions (`ExprKind::Var`, non-empty `ExprKind::Tuple`, and 0-ary
    /// pure variable-group definitions after `.cfg` `Def <- OtherDef`
    /// redirects). Consumers fold leaves and tuples on the fly so distinctness
    /// checks reject immediately on the first repeated variable without
    /// materializing an expanded tree.
    fn fold_tuple_view<T>(
        &self,
        e: &Expr,
        stack: &mut Vec<DefId>,
        depth: usize,
        on_var: &mut impl FnMut(VarId) -> Option<T>,
        on_tuple: &mut impl FnMut(Vec<T>) -> Option<T>,
    ) -> Option<T> {
        if depth > Self::VIEW_GROUP_RESOLUTION_LIMIT {
            return None;
        }
        match &*e.kind {
            ExprKind::Var(v) => (v.idx() < self.ip.prog.vars.len()).then_some(*v).and_then(on_var),
            ExprKind::Tuple(es) => {
                if es.is_empty() {
                    return None;
                }
                let mut items = Vec::with_capacity(es.len());
                for item in es {
                    items.push(self.fold_tuple_view(item, stack, depth + 1, on_var, on_tuple)?);
                }
                on_tuple(items)
            }
            ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                // `name = value` in the cfg replaces the definition with a
                // value; it is not a variable group, before or after redirect.
                if self.ip.has_def_value(*d) {
                    return None;
                }
                let d = self.ip.redirect_def(*d);
                if self.ip.has_def_value(d) || stack.contains(&d) {
                    return None;
                }
                let def = &self.ip.prog.defs[d.idx()];
                if !def.params.is_empty() || def.builtin.is_some() {
                    return None;
                }
                let DefKind::Op(body) = &def.kind else { return None };
                stack.push(d);
                let out = self.fold_tuple_view(body, stack, depth + 1, on_var, on_tuple);
                stack.pop();
                out
            }
            _ => None,
        }
    }

    /// Whether the declared tuple `VIEW` retains every state variable (a
    /// permutation of them), so a plain symmetry certificate covers it: the
    /// view is then a bijection on states and the orbit quotient is unchanged.
    pub fn view_retains_all(&self) -> bool {
        matches!(self.classify_view(), ViewKind::IdentityTuple(_))
    }

    /// Whether the declared `VIEW` is a pure (possibly nested) tuple of
    /// unprimed state variables retaining every state variable at least once
    /// (allowing repeated variables), with no `ordered_projection` or
    /// `has_projected_symmetry`.
    ///
    /// Such a `VIEW` is injective on concrete states and cannot raise an
    /// evaluation error, so under `SYMMETRY` it induces the exact same orbit
    /// quotient as plain symmetry reduction whenever TLC orbit comparison
    /// cannot raise an incomparable-value error.
    pub fn view_is_bijective_tuple(&self) -> bool {
        if self.view.is_none() || self.ordered_projection().is_some() || self.has_projected_symmetry() {
            return false;
        }
        let nvars = self.ip.prog.vars.len();
        if nvars == 0 {
            return false;
        }
        let mut retained = Vec::new();
        let mut stack = Vec::new();
        let ok = self
            .fold_tuple_view(
                self.view.as_ref().unwrap(),
                &mut stack,
                0,
                &mut |v| {
                    if !retained.contains(&v) {
                        retained.push(v);
                    }
                    Some(())
                },
                &mut |_| Some(()),
            )
            .is_some();
        ok && retained.len() == nvars
    }
}

fn narrow_value_scalarset_layout(
    lay: &tlx_value::ScalarsetLayout,
    node: &tlx_sema::optimize::ParsedRecordView,
) -> tlx_value::ScalarsetLayout {
    match (lay, node) {
        (tlx_value::ScalarsetLayout::Record(map), tlx_sema::optimize::ParsedRecordView::Record(entries)) => {
            let kept = map
                .iter()
                .filter_map(|(k, sub)| {
                    let child = entries.get(k.as_str())?;
                    Some((*k, narrow_value_scalarset_layout(sub, child)))
                })
                .collect();
            tlx_value::ScalarsetLayout::Record(kept).normalize()
        }
        _ => lay.clone(),
    }
}

/// Recover the source state variable of a single `PhaseField`-masked item in a
/// projected `VIEW` tuple (`[k \in DOMAIN v |-> ...]`, `[v EXCEPT ...]`, or
/// `IF cond THEN v ELSE sentinel`), so `view_scalarset_layout` preserves exact
/// per-slot `ScalarsetLayout`s even when upstream `DerivedState`/`Erasure`
/// omits other variables (`items.len() < var_layouts.len()`).
fn projected_item_source_var(e: &Expr) -> Option<VarId> {
    match &*e.kind {
        ExprKind::Var(v) => Some(*v),
        ExprKind::Except { base, .. } => projected_item_source_var(base),
        ExprKind::FnConstruct { bounds, .. } if bounds.len() == 1 => {
            if let ExprKind::Builtin { op: tlx_sema::builtins::Builtin::Domain, args } = &*bounds[0].set.kind {
                if args.len() == 1 {
                    return projected_item_source_var(&args[0]);
                }
            }
            None
        }
        ExprKind::If { then, els, .. } => projected_item_source_var(then).or_else(|| projected_item_source_var(els)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Interp;
    use tlx_sema::Program;

    const NESTED_VIEW: &str = r#"---- MODULE NestedView ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT Proc
VARIABLES pc, phase, ghost
serverVars == <<pc>>
logVars == <<phase>>
ghostVars == <<ghost>>
Init == pc = [p \in Proc |-> 0] /\ phase = FALSE /\ ghost = FALSE
Next == UNCHANGED <<pc, phase, ghost>>
Inv == TRUE
View == <<logVars, serverVars>>
====
"#;

    fn load_model(name: &str, tla: &str, cfg: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg);
        let program = Program::load(&dir.join(format!("{name}.tla")), &[]).unwrap();
        let ip = Interp::new(program, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        InterpModel::new(ip).unwrap()
    }

    #[test]
    fn declared_view_group_definitions_resolve_recursively_and_fail_closed() {
        let cfg = "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nVIEW View\n";
        // `<<logVars, serverVars>>` expands to `<<phase, pc>>` in that order.
        let m = load_model("NestedView", NESTED_VIEW, cfg);
        assert_eq!(m.tuple_view_vars(), Some(vec![VarId(1), VarId(0)]));
        assert_eq!(m.classify_view(), ViewKind::OmittingTuple(vec![VarId(1), VarId(0)]));
        assert!(m.has_non_identity_view());

        // A `.cfg` value assignment replaces the group with a value.
        let value = "CONSTANT Proc = {p1, p2}\nCONSTANT serverVars = <<1, 2>>\nINIT Init\nNEXT Next\nVIEW View\n";
        let mv = load_model("NestedView", NESTED_VIEW, value);
        assert!(mv.tuple_view_vars().is_none());
        assert_eq!(mv.classify_view(), ViewKind::Custom);
        assert!(mv.has_non_identity_view());

        // A `.cfg` `Def <- OtherDef` redirect is followed to the replacement group.
        let redirect = "CONSTANT Proc = {p1, p2}\nCONSTANT serverVars <- ghostVars\nINIT Init\nNEXT Next\nVIEW View\n";
        let mr = load_model("NestedView", NESTED_VIEW, redirect);
        assert_eq!(mr.tuple_view_vars(), Some(vec![VarId(1), VarId(2)]));
        assert_eq!(mr.classify_view(), ViewKind::OmittingTuple(vec![VarId(1), VarId(2)]));
    }

    #[test]
    fn view_kind_classifies_none_identity_omitting_duplicate_and_computed_views() {
        let tla = r#"---- MODULE ViewClassify ----
EXTENDS Naturals
VARIABLES a, b, c
abVars == <<a, b>>
allVars == <<abVars, c>>
Init == a = 0 /\ b = 0 /\ c = 0
Next == UNCHANGED <<a, b, c>>
FlatIdentity == <<a, b, c>>
NestedIdentity == <<abVars, c>>
WrappedIdentity == <<allVars>>
ReorderedIdentity == <<c, a, b>>
Omitting == <<a>>
Duplicate == <<a, a, b, c>>
Computed == <<a + 1, b, c>>
====
"#;
        let none = load_model("ViewClassify", tla, "INIT Init\nNEXT Next\n");
        assert_eq!(none.classify_view(), ViewKind::None);
        assert!(!none.has_non_identity_view());
        assert!(!none.view_retains_all());

        let flat = load_model("ViewClassify", tla, "INIT Init\nNEXT Next\nVIEW FlatIdentity\n");
        assert_eq!(flat.classify_view(), ViewKind::IdentityTuple(vec![VarId(0), VarId(1), VarId(2)]));
        assert!(!flat.has_non_identity_view());
        assert!(flat.view_retains_all());

        let nested = load_model("ViewClassify", tla, "INIT Init\nNEXT Next\nVIEW NestedIdentity\n");
        assert_eq!(nested.classify_view(), ViewKind::IdentityTuple(vec![VarId(0), VarId(1), VarId(2)]));
        assert!(!nested.has_non_identity_view());

        let wrapped = load_model("ViewClassify", tla, "INIT Init\nNEXT Next\nVIEW WrappedIdentity\n");
        assert_eq!(wrapped.classify_view(), ViewKind::IdentityTuple(vec![VarId(0), VarId(1), VarId(2)]));
        assert!(!wrapped.has_non_identity_view());

        let reordered = load_model("ViewClassify", tla, "INIT Init\nNEXT Next\nVIEW ReorderedIdentity\n");
        assert_eq!(reordered.classify_view(), ViewKind::IdentityTuple(vec![VarId(2), VarId(0), VarId(1)]));
        assert!(!reordered.has_non_identity_view());
        assert!(reordered.view_retains_all());

        let omitting = load_model("ViewClassify", tla, "INIT Init\nNEXT Next\nVIEW Omitting\n");
        assert_eq!(omitting.classify_view(), ViewKind::OmittingTuple(vec![VarId(0)]));
        assert!(omitting.has_non_identity_view());
        assert!(!omitting.view_retains_all());

        let dup = load_model("ViewClassify", tla, "INIT Init\nNEXT Next\nVIEW Duplicate\n");
        assert_eq!(dup.classify_view(), ViewKind::Custom);
        assert!(dup.has_non_identity_view());
        assert!(!dup.view_retains_all());
        assert!(dup.view_is_bijective_tuple(), "view_is_bijective_tuple retains duplicate-tolerant compiled fast path");

        let computed = load_model("ViewClassify", tla, "INIT Init\nNEXT Next\nVIEW Computed\n");
        assert_eq!(computed.classify_view(), ViewKind::Custom);
        assert!(computed.has_non_identity_view());
        assert!(!computed.view_retains_all());
        assert!(!computed.view_is_bijective_tuple());
    }

    #[test]
    fn shared_subgroup_view_rejects_duplicate_early_without_tree_blowup() {
        // 28 levels of doubling shared definitions (`2^28` leaves if fully
        // expanded) sit comfortably inside `VIEW_GROUP_RESOLUTION_LIMIT` (64).
        // First verify the same nesting depth without duplicates is accepted,
        // then verify `tuple_view_vars` rejects the doubling DAG immediately at
        // the first repeated variable rather than materializing an expanded tree.
        let mut defs = String::from("h0 == <<pc>>\ng0 == <<pc>>\n");
        for i in 1..=28 {
            defs.push_str(&format!("h{i} == <<h{}>>\n", i - 1));
            defs.push_str(&format!("g{i} == <<g{}, g{}>>\n", i - 1, i - 1));
        }
        let spec = format!(
            "---- MODULE SharedView ----\nVARIABLE pc\n{defs}Init == pc = 0\nNext == UNCHANGED pc\nViewOk == h28\nViewDup == g28\n====\n"
        );
        let dir = tlx_testkit::TempDir::new("shared-view-dag");
        let path = dir.write("SharedView.tla", &spec);
        let ok_cfg = "INIT Init\nNEXT Next\nVIEW ViewOk\n";
        let ok_prog = Program::load(&path, &[]).unwrap();
        let ok_model = InterpModel::new(Interp::new(ok_prog, tlx_front::cfg::parse_cfg(ok_cfg).unwrap()).unwrap()).unwrap();
        assert_eq!(ok_model.classify_view(), ViewKind::IdentityTuple(vec![VarId(0)]));

        let dup_cfg = "INIT Init\nNEXT Next\nVIEW ViewDup\n";
        let dup_prog = Program::load(&path, &[]).unwrap();
        let dup_model = InterpModel::new(Interp::new(dup_prog, tlx_front::cfg::parse_cfg(dup_cfg).unwrap()).unwrap()).unwrap();
        assert_eq!(dup_model.classify_view(), ViewKind::Custom);
    }

    #[test]
    fn view_scalarset_layout_narrows_nested_projected_record_for_int_scalarsets() {
        let tla = r#"---- MODULE NestedLayout ----
EXTENDS Naturals
CONSTANT Node
VARIABLES active, meta
Init == active = {} /\ meta = [cfg |-> [owner |-> {}, tag |-> "init"], note |-> 0]
Next ==
    \E n \in Node :
        /\ active' = active \union {n}
        /\ meta' = [meta EXCEPT !.cfg.owner = @ \union {n}, !.cfg.tag = "step", !.note = 1]
Inv == active \subseteq Node /\ meta.cfg.owner \subseteq Node
====
"#;
        let cfg = "CONSTANT Node = {1, 2, 3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let mut m = load_model("NestedLayout", tla, cfg);
        let applied = m.project_state();
        assert!(applied.is_some(), "expected nested record erasure");

        let int_set = tlx_value::ScalarsetLayout::Set(Box::new(tlx_value::ScalarsetLayout::IntKey));
        let mut inner =
            vec![(tlx_value::Sym::new("owner"), int_set.clone()), (tlx_value::Sym::new("tag"), tlx_value::ScalarsetLayout::Plain)];
        inner.sort_by_key(|(k, _)| *k);
        let mut outer = vec![
            (tlx_value::Sym::new("cfg"), tlx_value::ScalarsetLayout::Record(inner.into_boxed_slice())),
            (tlx_value::Sym::new("note"), tlx_value::ScalarsetLayout::Plain),
        ];
        outer.sort_by_key(|(k, _)| *k);
        let var_layouts = vec![int_set.clone(), tlx_value::ScalarsetLayout::Record(outer.into_boxed_slice())];

        let narrowed = m.view_scalarset_layout(&var_layouts).expect("narrowed view layout");
        let expected_inner = tlx_value::ScalarsetLayout::Record(vec![(tlx_value::Sym::new("owner"), int_set.clone())].into_boxed_slice());
        let expected_outer = tlx_value::ScalarsetLayout::Record(vec![(tlx_value::Sym::new("cfg"), expected_inner)].into_boxed_slice());
        let expected = tlx_value::ScalarsetLayout::Tuple(vec![int_set, expected_outer].into_boxed_slice()).normalize();
        assert_eq!(narrowed, expected);
    }
}
