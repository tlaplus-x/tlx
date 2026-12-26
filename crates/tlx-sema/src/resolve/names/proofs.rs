//! SANY's checks on theorems, proofs and USE / HIDE: the scopes of NEW,
//! TAKE, PICK, DEFINE and step names, facts and DEF clauses, labels, and
//! RECURSIVE sections.

use std::sync::Arc;

use tlx_front::ast::{self, Span};

use super::{proof_origin, simple_entry, Checker, Entry, Kind, LabelInfo, ModIdx, NameScope, Origin, ANY};

const HIDE_FACT: &str = "The only expression allowed as a fact in a HIDE is \nthe name of a theorem, assumption, or step.";
const NESTED_LABEL: &str = "Label not allowed within scope of declaration in nested ASSUME/PROVE.";
const NOT_A_DEF: &str = "DEF clause entry should describe a defined operator.";

/// Saved label state (see `Checker::enter_def`).
type LabelState = (usize, Option<&'static str>);

/// Resolved target of a qualified `prefix!name` reference.
enum QualifiedTarget {
    UnknownRoot,
    Symbol { entry: Entry, label: String },
    InstanceDecl { label: String },
    LabelChain { target: Entry, def_idx: usize, def_label: String },
    Missing { label: String },
}

fn collect_expr_labels(e: &ast::Expr, out: &mut Vec<LabelInfo>) {
    match &*e.kind {
        ast::ExprKind::Label { name, params, body } => {
            let mut children = Vec::new();
            collect_expr_labels(body, &mut children);
            out.push(LabelInfo { name: name.name.clone(), arity: params.len(), children: children.into() });
        }
        ast::ExprKind::Let { body, .. } => collect_expr_labels(body, out),
        _ => ast::each_child(e, &mut |k| collect_expr_labels(k, out)),
    }
}

fn collect_assume_prove_labels(ap: &ast::AssumeProve, out: &mut Vec<LabelInfo>) {
    for a in &ap.assumes {
        match a {
            ast::Assumption::Expr(e) => collect_expr_labels(e, out),
            ast::Assumption::New(nd) => {
                if let Some(s) = &nd.set {
                    collect_expr_labels(s, out);
                }
            }
            ast::Assumption::AssumeProve(inner) => collect_assume_prove_labels(inner, out),
        }
    }
    collect_expr_labels(&ap.prove, out);
}

fn collect_stmt_labels(s: &ast::Stmt, out: &mut Vec<LabelInfo>) {
    match s {
        ast::Stmt::Expr(e) => collect_expr_labels(e, out),
        ast::Stmt::AssumeProve(ap) => collect_assume_prove_labels(ap, out),
    }
}

fn labels_of_expr(e: &ast::Expr) -> Option<Arc<[LabelInfo]>> {
    let mut out = Vec::new();
    collect_expr_labels(e, &mut out);
    (!out.is_empty()).then(|| out.into())
}

fn labels_of_step(kind: &ast::StepKind) -> Option<Arc<[LabelInfo]>> {
    let mut out = Vec::new();
    match kind {
        ast::StepKind::Assert(s) | ast::StepKind::Suffices(s) => collect_stmt_labels(s, &mut out),
        ast::StepKind::Have(e) | ast::StepKind::Case(e) | ast::StepKind::Pick(_, e) => collect_expr_labels(e, &mut out),
        ast::StepKind::Witness(_)
        | ast::StepKind::Take(_)
        | ast::StepKind::Define(_)
        | ast::StepKind::UseOrHide(_)
        | ast::StepKind::Instance(_)
        | ast::StepKind::Qed => {}
    }
    (!out.is_empty()).then(|| out.into())
}

fn is_def_entry(found: &Entry, name: &str) -> bool {
    match found.kind {
        Kind::Op | Kind::Fn(_) | Kind::Builtin | Kind::Instance => true,
        Kind::Theorem => !name.starts_with('<'),
        Kind::Constant | Kind::Variable | Kind::Param | Kind::Step(_) => false,
    }
}

impl Checker<'_> {
    /// `Module::proofs[j]` of module `m`; `pending`: the RECURSIVE
    /// declarations not yet defined.
    pub(super) fn proof_unit(&mut self, sc: &mut NameScope, m: ModIdx, j: usize, pu: &ast::ProofUnit, pending: &[(Arc<str>, Span)]) {
        match pu {
            ast::ProofUnit::UseOrHide(u) => {
                if !pending.is_empty() {
                    self.error(u.span, "A USE or HIDE may not appear within a recursive definition section.".into());
                }
                self.use_or_hide(sc, u);
            }
            ast::ProofUnit::Theorem { name, stmt, proof, span } => {
                // A named theorem with an expression statement is also a
                // `Unit::Theorem`, already checked (and bound).
                let done = name.is_some() && matches!(stmt, ast::Stmt::Expr(_));
                let mark = sc.locals.len();
                if !done {
                    if !pending.is_empty() {
                        self.error(*span, "A THEOREM may not appear within a recursive definition section.".into());
                    }
                    // Labels are allowed in named theorems only.
                    let saved_proof = std::mem::replace(&mut self.in_proof, true);
                    let saved = if name.is_some() { Some(self.enter_def(mark)) } else { None };
                    self.stmt(sc, stmt);
                    if let Some(s) = saved {
                        self.leave_def(s);
                    }
                    self.in_proof = saved_proof;
                    // The name is visible in the proof.
                    if let Some(n) = name {
                        let mname = self.mod_name(m);
                        self.bind_own(sc, &n.name, simple_entry(Kind::Theorem, 0, n.span, proof_origin(m, j), &mname), false);
                    }
                }
                if let Some(p) = proof {
                    let saved_proof = std::mem::replace(&mut self.in_proof, true);
                    self.proof(sc, p);
                    self.in_proof = saved_proof;
                }
                sc.locals.truncate(mark);
            }
        }
    }

    /// Start checking a definition-like body (labels allowed, their
    /// parameters bound by `locals[mark..]`).
    fn enter_def(&mut self, mark: usize) -> LabelState {
        let saved = (self.label_mark, self.label_ban);
        self.label_mark = mark;
        self.label_ban = None;
        self.label_levels.push(Vec::new());
        saved
    }

    fn leave_def(&mut self, saved: LabelState) {
        self.label_levels.pop();
        (self.label_mark, self.label_ban) = saved;
    }

    /// Bind an identifier introduced by NEW, TAKE or PICK.
    fn bind_new(&mut self, sc: &mut NameScope, id: &ast::Ident, arity: usize) {
        let e = simple_entry(Kind::Constant, arity, id.span, Origin::Local, &self.mod_name(self.cur_mod));
        if let Some(old) = self.lookup(sc, &id.name).cloned() {
            self.conflict(&id.name, &old, &e);
        }
        sc.locals.push((id.name.clone(), e));
    }

    /// A statement; the NEW declarations of an ASSUME/PROVE stay bound.
    fn stmt(&mut self, sc: &mut NameScope, s: &ast::Stmt) {
        match s {
            ast::Stmt::Expr(e) => self.expr(sc, e),
            ast::Stmt::AssumeProve(ap) => self.assume_prove(sc, ap, false),
        }
    }

    fn assume_prove(&mut self, sc: &mut NameScope, ap: &ast::AssumeProve, nested: bool) {
        let saved = self.label_ban;
        for a in &ap.assumes {
            match a {
                ast::Assumption::Expr(e) => self.expr(sc, e),
                ast::Assumption::New(nd) => {
                    if let Some(s) = &nd.set {
                        self.expr(sc, s);
                    }
                    self.bind_new(sc, &nd.decl.name, nd.decl.arity);
                    if nested && self.label_ban.is_none() {
                        self.label_ban = Some(NESTED_LABEL);
                    }
                }
                ast::Assumption::AssumeProve(inner) => {
                    let mark = sc.locals.len();
                    self.assume_prove(sc, inner, true);
                    sc.locals.truncate(mark);
                }
            }
        }
        self.expr(sc, &ap.prove);
        self.label_ban = saved;
    }

    fn binders(&mut self, sc: &mut NameScope, b: &ast::Binders) {
        match b {
            ast::Binders::Bounded(bs) => {
                for x in bs {
                    self.expr(sc, &x.set);
                }
                for x in bs {
                    let vs = match &x.vars {
                        ast::BoundVars::Many(v) | ast::BoundVars::Tuple(v) => v,
                    };
                    for v in vs {
                        self.bind_new(sc, v, 0);
                    }
                }
            }
            ast::Binders::Unbounded(vs) => {
                for v in vs {
                    self.bind_new(sc, v, 0);
                }
            }
        }
    }

    fn src_byte_at(&self, span: Span) -> Option<u8> {
        self.p.files.get(span.file.0 as usize)?.src.as_bytes().get(span.start as usize).copied()
    }

    /// Whether an assertion step's expression is wrapped in outer parentheses
    /// (dropped during CST lowering), e.g. `<1>1. (1 = 2)` or `<1>2. (@ = 2)`.
    fn step_has_outer_parens(&self, st: &ast::Step, e: &ast::Expr) -> bool {
        if st.id.span.file != e.span.file || st.id.span.end > e.span.start {
            return false;
        }
        let Some(file) = self.p.files.get(e.span.file.0 as usize) else {
            return false;
        };
        let Some(between) = file.src.get(st.id.span.end as usize..e.span.start as usize) else {
            return false;
        };
        tlx_front::parse::blank_comments(between).contains('(')
    }

    /// If assertion step `st` is an unparenthesized top-level binary infix
    /// expression (`a op b`, `a /\ b`, `a \/ b`, excluding `\X`), return its
    /// `(lhs, rhs)` operands. Matches SANY's `N_InfixExpr` rule for chained `@`
    /// proof steps.
    fn top_level_infix_step<'a>(&self, st: &ast::Step, e: &'a ast::Expr) -> Option<(&'a ast::Expr, &'a ast::Expr)> {
        if self.step_has_outer_parens(st, e) {
            return None;
        }
        match &*e.kind {
            ast::ExprKind::OpAppl { prefix, name, args }
                if prefix.is_empty()
                    && args.len() == 2
                    && name.name.as_ref() != "\\X"
                    && args[0].span.end <= name.span.start
                    && name.span.end <= args[1].span.start =>
            {
                Some((&args[0], &args[1]))
            }
            ast::ExprKind::And(es) | ast::ExprKind::Or(es)
                if es.len() == 2 && (es[0].span.start == e.span.start || self.src_byte_at(e.span) == Some(b'(')) =>
            {
                Some((&es[0], &es[1]))
            }
            _ => None,
        }
    }

    fn proof(&mut self, sc: &mut NameScope, p: &ast::Proof) {
        match p {
            ast::Proof::Leaf { by, .. } => {
                if let Some(b) = by {
                    self.use_body(sc, b, false);
                }
            }
            ast::Proof::Steps(steps) => {
                let mark = sc.locals.len();
                let mut prev_infix = false;
                for st in steps {
                    prev_infix = self.step(sc, st, prev_infix);
                }
                sc.locals.truncate(mark);
            }
        }
    }

    fn step(&mut self, sc: &mut NameScope, st: &ast::Step, prev_infix: bool) -> bool {
        use ast::StepKind as S;
        let mark = sc.locals.len();
        // Names that stay bound for the rest of the proof.
        let mut keep: Vec<(Arc<str>, Entry)> = Vec::new();
        let mut next_prev_infix = false;
        let saved = self.enter_def(mark);
        let what = match &st.kind {
            S::Assert(_) | S::Define(_) | S::UseOrHide(_) | S::Instance(_) => None,
            S::Suffices(_) => Some("SUFFICES"),
            S::Have(_) => Some("HAVE"),
            S::Witness(_) => Some("WITNESS"),
            S::Take(_) => Some("TAKE"),
            S::Case(_) => Some("CASE"),
            S::Pick(..) => Some("PICK"),
            S::Qed => Some("QED step"),
        };
        match &st.kind {
            S::Assert(s) => {
                if let ast::Stmt::Expr(e) = s {
                    if let Some((lhs, _)) = self.top_level_infix_step(st, e) {
                        next_prev_infix = true;
                        let at_span =
                            (prev_infix && matches!(&*lhs.kind, ast::ExprKind::At) && e.span.start == lhs.span.start).then_some(lhs.span);
                        let saved_at = std::mem::replace(&mut self.proof_at_span, at_span);
                        self.expr(sc, e);
                        self.proof_at_span = saved_at;
                    } else {
                        self.expr(sc, e);
                    }
                } else {
                    self.stmt(sc, s);
                }
                self.leave_def(saved);
                self.sub_proof(sc, st);
                sc.locals.truncate(mark);
            }
            S::Suffices(s) => {
                // The NEW declarations are visible in the rest of the proof,
                // not in the proof of the SUFFICES step.
                self.stmt(sc, s);
                self.leave_def(saved);
                keep = sc.locals.split_off(mark);
                self.sub_proof(sc, st);
            }
            S::Pick(b, e) => {
                self.binders(sc, b);
                self.expr(sc, e);
                self.leave_def(saved);
                keep = sc.locals.split_off(mark);
                self.sub_proof(sc, st);
            }
            S::Case(e) => {
                self.expr(sc, e);
                self.leave_def(saved);
                self.sub_proof(sc, st);
            }
            S::Qed => {
                self.leave_def(saved);
                self.sub_proof(sc, st);
            }
            S::Have(e) => {
                self.expr(sc, e);
                self.leave_def(saved);
            }
            S::Witness(es) => {
                for e in es {
                    self.expr(sc, e);
                }
                self.leave_def(saved);
            }
            S::Take(b) => {
                self.binders(sc, b);
                self.leave_def(saved);
            }
            S::UseOrHide(u) => {
                self.leave_def(saved);
                self.use_or_hide(sc, u);
            }
            S::Define(units) => {
                self.leave_def(saved);
                let mname = self.mod_name(self.cur_mod);
                for u in units {
                    match u {
                        ast::Unit::OpDef(od) => {
                            self.op_def(sc, od);
                            let entry = self.local_op_def_entry(od, &mname);
                            self.bind_own(sc, &od.name.name, entry, true);
                        }
                        ast::Unit::FnDef(fd) => {
                            let entry = self.local_fn_def_entry(fd, &mname);
                            self.bind_own(sc, &fd.name.name, entry, true);
                            self.fn_def(sc, fd);
                        }
                        ast::Unit::Instance(inst) => self.proof_instance(sc, inst),
                        _ => {}
                    }
                }
            }
            S::Instance(inst) => {
                self.leave_def(saved);
                self.proof_instance(sc, inst);
            }
        }
        sc.locals.extend(keep);
        // A step name `<1>a` (not an unnamed `<1>`).
        if !st.id.name.ends_with('>') {
            let mut e = simple_entry(Kind::Step(what), 0, st.id.span, Origin::Local, &self.mod_name(self.cur_mod));
            e.labels = labels_of_step(&st.kind);
            sc.locals.push((st.id.name.clone(), e));
        }
        next_prev_infix
    }

    fn sub_proof(&mut self, sc: &mut NameScope, st: &ast::Step) {
        if let Some(p) = &st.proof {
            self.proof(sc, p);
        }
    }

    pub(in crate::resolve) fn local_op_def_entry(&self, od: &ast::OpDef, module: &Arc<str>) -> Entry {
        let mut entry = super::op_def_entry(od, Origin::Local, module);
        entry.labels = labels_of_expr(&od.body);
        entry
    }

    pub(in crate::resolve) fn local_fn_def_entry(&self, fd: &ast::FnDef, module: &Arc<str>) -> Entry {
        let mut entry = super::fn_def_entry(fd, Origin::Local, module);
        entry.labels = labels_of_expr(&fd.body);
        entry
    }

    pub(in crate::resolve) fn local_instance_entry(&mut self, m: ModIdx, inst: &ast::Instance, span: Span, module: &Arc<str>) -> Entry {
        let mut entry = super::instance_entry(inst, span, Origin::Local, module);
        entry.qualified = Some(self.qualified_exports_of_instance(m, inst, false));
        entry
    }

    fn proof_instance(&mut self, sc: &mut NameScope, inst: &ast::Instance) {
        let m = self.cur_mod;
        self.instance(sc, m, inst);
        if let Some(n) = &inst.name {
            let mname = self.mod_name(m);
            let e = self.local_instance_entry(m, inst, n.span, &mname);
            self.bind_own(sc, &n.name, e, true);
        }
    }

    fn use_or_hide(&mut self, sc: &mut NameScope, u: &ast::UseOrHide) {
        self.use_body(sc, &u.body, u.hide);
    }

    fn entry_labels(&self, entry: &Entry) -> Vec<LabelInfo> {
        if let Some(ls) = &entry.labels {
            return ls.to_vec();
        }
        let Origin::Unit(m, ui, _) = entry.origin else {
            return Vec::new();
        };
        let ast = &self.p.mods[m].ast;
        let mut out = Vec::new();
        if ui >= usize::MAX / 2 {
            let j = ui - usize::MAX / 2;
            if let Some((_, ast::ProofUnit::Theorem { stmt, .. })) = ast.proofs.get(j) {
                collect_stmt_labels(stmt, &mut out);
            }
        } else if let Some(unit) = ast.units.get(ui) {
            match unit {
                ast::Unit::OpDef(od) => collect_expr_labels(&od.body, &mut out),
                ast::Unit::FnDef(fd) => collect_expr_labels(&fd.body, &mut out),
                ast::Unit::Theorem { body, .. } | ast::Unit::Assume { body, .. } => collect_expr_labels(body, &mut out),
                _ => {}
            }
        }
        out
    }

    fn check_label_chain(&mut self, labels: &[LabelInfo], chain: &[(&ast::Ident, usize)], op_arg: bool) -> Option<usize> {
        let mut cur = labels;
        let mut total_arity = 0;
        for &(lbl, nargs) in chain {
            let Some(found) = cur.iter().find(|l| l.name == lbl.name) else {
                self.error(lbl.span, format!("Cannot find label `{}'.", lbl.name));
                return None;
            };
            if op_arg {
                total_arity += found.arity;
            } else if nargs != found.arity {
                self.error(lbl.span, format!("label `{}` has {} parameter(s), {nargs} argument(s) given", lbl.name, found.arity));
            }
            cur = &found.children;
        }
        Some(total_arity)
    }

    fn instance_prefix_params(root: &Entry, prefix: &[ast::NamePrefix], inst_count: usize) -> (usize, bool) {
        if inst_count == 0 {
            return (0, false);
        }
        let mut total = root.arity.unwrap_or(0);
        let mut has_ho = root.params.iter().any(|&p| p > 0);
        if let Some(qmap) = root.qualified.as_ref() {
            let mut path: Vec<Arc<str>> = Vec::with_capacity(inst_count);
            for p in prefix.iter().skip(1).take(inst_count - 1) {
                path.push(p.name.name.clone());
                if let Some(slot) = qmap.get(&path) {
                    total += slot.value.arity.unwrap_or(0);
                    has_ho |= slot.value.params.iter().any(|&a| a > 0);
                }
            }
        }
        (total, has_ho)
    }

    /// Validate a bare qualified operator argument (`I!Foo`, `S!Op`, `I!Op!L`, ...)
    /// inside a proof context against the expected operator arity (`ANY` if unknown).
    pub(super) fn check_qualified_proof_op_arg(
        &mut self,
        sc: &mut NameScope,
        prefix: &[ast::NamePrefix],
        name: &ast::Ident,
        arity: usize,
        ctx: Option<(&str, usize)>,
        span: Span,
    ) {
        self.prefix_args(sc, prefix);
        if arity != ANY {
            if let Some(sel) = prefix.iter().find(|p| !p.args.is_empty()) {
                self.error(sel.name.span, format!("Selector `{}' should not have argument(s).", sel.name.name));
                return;
            }
        }
        let (root, target) = self.resolve_qualified_target(sc, prefix, name);
        match target {
            QualifiedTarget::UnknownRoot => {}
            QualifiedTarget::InstanceDecl { label } | QualifiedTarget::Missing { label } => {
                self.error(span, format!("Unknown operator: `{label}'."));
            }
            QualifiedTarget::Symbol { entry, label } => {
                if arity == ANY {
                    return;
                }
                if entry.kind == Kind::Instance {
                    self.error(span, format!("Operator name {label} is incomplete."));
                    return;
                }
                let (pref_arity, pref_ho) = root.as_ref().map_or((0, false), |r| Self::instance_prefix_params(r, prefix, prefix.len()));
                if let Some(own_a) = entry.arity {
                    let has_ho = pref_ho || (entry.kind == Kind::Op && entry.params.iter().any(|&p| p > 0));
                    self.check_op_arg_signature(pref_arity + own_a, has_ho, arity, ctx, span);
                }
            }
            QualifiedTarget::LabelChain { target, def_idx, .. } => {
                let labels = self.entry_labels(&target);
                let mut chain: Vec<(&ast::Ident, usize)> = prefix[def_idx + 1..].iter().map(|p| (&p.name, p.args.len())).collect();
                chain.push((name, 0));
                let Some(label_arity) = self.check_label_chain(&labels, &chain, true) else {
                    return;
                };
                if arity == ANY {
                    return;
                }
                let (pref_arity, pref_ho) = root.as_ref().map_or((0, false), |r| Self::instance_prefix_params(r, prefix, def_idx));
                if let Some(own_a) = target.arity {
                    let has_ho = pref_ho || (target.kind == Kind::Op && target.params.iter().any(|&p| p > 0));
                    self.check_op_arg_signature(pref_arity + own_a + label_arity, has_ho, arity, ctx, span);
                }
            }
        }
    }

    fn check_instance_prefix_arities(&mut self, root: &Entry, prefix: &[ast::NamePrefix], inst_count: usize) {
        if inst_count == 0 {
            return;
        }
        if let Some(a) = root.arity {
            if a != prefix[0].args.len() {
                self.error(prefix[0].name.span, format!("The operator {} requires {a} arguments.", prefix[0].name.name));
            }
        }
        let Some(qmap) = root.qualified.as_ref() else { return };
        let mut path: Vec<Arc<str>> = Vec::with_capacity(inst_count);
        for p in prefix.iter().skip(1).take(inst_count - 1) {
            path.push(p.name.name.clone());
            if let Some(slot) = qmap.get(&path) {
                if let Some(a) = slot.value.arity {
                    if a != p.args.len() {
                        let label = super::qualified_label(&prefix[0].name.name, &path);
                        self.error(p.name.span, format!("The operator {label} requires {a} arguments."));
                    }
                }
            }
        }
    }

    fn resolve_qualified_target(
        &mut self,
        sc: &NameScope,
        prefix: &[ast::NamePrefix],
        name: &ast::Ident,
    ) -> (Option<Entry>, QualifiedTarget) {
        let Some(root) = self.use_name(sc, &prefix[0].name) else {
            return (None, QualifiedTarget::UnknownRoot);
        };
        let full_path: Vec<Arc<str>> = prefix[1..].iter().map(|p| p.name.name.clone()).chain(std::iter::once(name.name.clone())).collect();
        let label = super::qualified_label(&prefix[0].name.name, &full_path);
        let target = match root.kind {
            Kind::Instance => {
                if let Some(qmap) = root.qualified.as_ref() {
                    if let Some(slot) = qmap.get(&full_path) {
                        if slot.value.is_decl_entry() {
                            QualifiedTarget::InstanceDecl { label }
                        } else {
                            QualifiedTarget::Symbol { entry: slot.value.clone(), label }
                        }
                    } else {
                        let mut matched = None;
                        for k in (1..full_path.len()).rev() {
                            if let Some(slot) = qmap.get(&full_path[..k]) {
                                if matches!(slot.value.kind, Kind::Op | Kind::Fn(_) | Kind::Theorem) {
                                    let def_label = super::qualified_label(&prefix[0].name.name, &full_path[..k]);
                                    matched = Some(QualifiedTarget::LabelChain { target: slot.value.clone(), def_idx: k, def_label });
                                    break;
                                }
                            }
                        }
                        matched.unwrap_or(QualifiedTarget::Missing { label })
                    }
                } else {
                    QualifiedTarget::Missing { label }
                }
            }
            Kind::Op | Kind::Fn(_) | Kind::Theorem | Kind::Step(_) => {
                QualifiedTarget::LabelChain { target: root.clone(), def_idx: 0, def_label: prefix[0].name.name.to_string() }
            }
            Kind::Constant | Kind::Variable | Kind::Param | Kind::Builtin => QualifiedTarget::Missing { label },
        };
        (Some(root), target)
    }

    /// Validate a qualified application or label path inside a proof fact or expression.
    pub(super) fn check_qualified_proof_appl(
        &mut self,
        sc: &mut NameScope,
        prefix: &[ast::NamePrefix],
        name: &ast::Ident,
        args: &[ast::Expr],
        span: Span,
        hide: bool,
    ) {
        self.prefix_args(sc, prefix);
        let (root, target) = self.resolve_qualified_target(sc, prefix, name);
        match target {
            QualifiedTarget::UnknownRoot => {
                for a in args {
                    self.operand(sc, a, ANY, None);
                }
            }
            QualifiedTarget::Symbol { entry, label } => {
                if let Some(ref root) = root {
                    self.check_instance_prefix_arities(root, prefix, prefix.len());
                }
                if hide && (!args.is_empty() || !matches!(entry.kind, Kind::Theorem | Kind::Step(_))) {
                    self.error(span, HIDE_FACT.into());
                }
                self.check_resolved_appl(sc, &entry, &label, args, span);
            }
            QualifiedTarget::LabelChain { target, def_idx, def_label } => {
                if hide {
                    self.error(span, HIDE_FACT.into());
                }
                if let Some(ref root) = root {
                    self.check_instance_prefix_arities(root, prefix, def_idx);
                }
                if let Some(a) = target.arity {
                    if a != prefix[def_idx].args.len() {
                        self.error(span, format!("The operator {def_label} requires {a} arguments."));
                    }
                }
                for a in args {
                    self.expr(sc, a);
                }
                let labels = self.entry_labels(&target);
                let mut chain: Vec<(&ast::Ident, usize)> = prefix[def_idx + 1..].iter().map(|p| (&p.name, p.args.len())).collect();
                chain.push((name, args.len()));
                self.check_label_chain(&labels, &chain, false);
            }
            QualifiedTarget::InstanceDecl { label } | QualifiedTarget::Missing { label } => {
                self.error(span, format!("Unknown operator: `{label}'."));
                if hide {
                    self.error(span, HIDE_FACT.into());
                }
                for a in args {
                    self.operand(sc, a, ANY, None);
                }
            }
        }
    }

    /// The facts and DEF clause of a USE, HIDE or BY.
    fn use_body(&mut self, sc: &mut NameScope, b: &ast::UseBody, hide: bool) {
        let saved_proof = std::mem::replace(&mut self.in_proof, true);
        for f in &b.facts {
            let ast::Fact::Expr(e) = f else { continue };
            match &*e.kind {
                // The name of a fact (a step name can be used as a fact
                // whatever the step is).
                ast::ExprKind::OpAppl { prefix, name, args } if prefix.is_empty() && args.is_empty() => {
                    let found = self.use_name(sc, name);
                    if hide {
                        if found.is_some_and(|f| !matches!(f.kind, Kind::Theorem | Kind::Step(_))) {
                            self.error(e.span, HIDE_FACT.into());
                        }
                    } else if let Some(op) = found {
                        if let Some(a) = op.arity {
                            if a != 0 && op.kind != Kind::Instance {
                                self.error(e.span, format!("The operator {} requires {a} arguments.", name.name));
                            }
                        }
                    }
                }
                ast::ExprKind::OpAppl { prefix, name, args } if !prefix.is_empty() => {
                    self.check_qualified_proof_appl(sc, prefix, name, args, e.span, hide);
                }
                _ => {
                    if hide {
                        self.error(e.span, HIDE_FACT.into());
                    }
                    self.expr(sc, e);
                }
            }
        }
        for d in &b.defs {
            let ast::Fact::Expr(e) = d else { continue };
            let ast::ExprKind::OpAppl { prefix, name, args } = &*e.kind else { continue };
            if !args.is_empty() {
                self.error(e.span, NOT_A_DEF.into());
            } else if !prefix.is_empty() {
                self.prefix_args(sc, prefix);
                if let Some(sel) = prefix.iter().find(|p| !p.args.is_empty()) {
                    self.error(sel.name.span, format!("Selector `{}' should not have argument(s).", sel.name.name));
                    self.error(e.span, NOT_A_DEF.into());
                    continue;
                }
                match self.resolve_qualified_target(sc, prefix, name).1 {
                    QualifiedTarget::UnknownRoot => {}
                    QualifiedTarget::Symbol { entry, .. } => {
                        if !is_def_entry(&entry, &name.name) {
                            self.error(e.span, NOT_A_DEF.into());
                        }
                    }
                    QualifiedTarget::LabelChain { target, def_idx, .. } => {
                        let labels = self.entry_labels(&target);
                        let mut chain: Vec<(&ast::Ident, usize)> = prefix[def_idx + 1..].iter().map(|p| (&p.name, p.args.len())).collect();
                        chain.push((name, 0));
                        self.check_label_chain(&labels, &chain, false);
                        self.error(e.span, NOT_A_DEF.into());
                    }
                    QualifiedTarget::InstanceDecl { label } | QualifiedTarget::Missing { label } => {
                        self.error(e.span, format!("Unknown operator: `{label}'."));
                        self.error(e.span, NOT_A_DEF.into());
                    }
                }
            } else if let Some(found) = self.use_name(sc, name) {
                if !is_def_entry(&found, &name.name) {
                    self.error(e.span, NOT_A_DEF.into());
                }
            }
        }
        self.in_proof = saved_proof;
    }
}
