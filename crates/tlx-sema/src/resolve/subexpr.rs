//! Subexpression references `D!sel` (SANY's Subexpression algorithm,
//! tla2sany/semantic/Generator.java).
//!
//! A selected subexpression becomes a synthetic definition with the selected
//! definition's parameters, context and module, memoized per (definition,
//! normalized selector path). Selecting the body of a binding construct
//! (`!(e1, ..., en)`) or a labeled expression with parameters
//! (`!lab(e1, ..., en)`) lifts it out of the construct: the bound
//! identifiers become extra parameters of the synthetic definition, and the
//! selector's arguments extra arguments of the reference. Selections inside
//! a LET body keep the LET definitions around the selected expression.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::sync::Arc;

use tlx_front::ast::{self, Span};

use super::{DefSrc, DefState, DefUnit, Env, Program};
use crate::hir::*;

/// Normalized selector (for memoizing synthetic subexpression definitions).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum SelKey {
    Index(usize),
    Left,
    Right,
    /// `!(args)` with this many arguments.
    Args(usize),
    /// `!@`.
    At,
    /// `!:`.
    Colon,
    Label(Arc<str>, usize),
}

/// The result of following a selector path.
struct Selected {
    body: ast::Expr,
    /// Bound identifiers (and parameters of selected LET definitions)
    /// lifted into parameters.
    params: Vec<ast::OpDecl>,
    /// Definitions of the LETs the selection went into (outermost first).
    lets: Vec<Vec<ast::Unit>>,
    /// Monotonic counter for synthetic `$subexpr_<name>_<n>` parameter names.
    fresh_id: usize,
}

impl Selected {
    fn name_in_lets(lets: &[Vec<ast::Unit>], name: &str) -> bool {
        lets.iter().any(|defs| defs.iter().any(|u| unit_binds_name(u, name)))
    }

    fn name_collides(&self, outer_params: &[ast::OpParam], extra_lets: &[Vec<ast::Unit>], name: &str) -> bool {
        Self::name_in_lets(&self.lets, name)
            || Self::name_in_lets(extra_lets, name)
            || outer_params.iter().any(|p| &*p.name.name == name)
            || self.params.iter().any(|p| &*p.name.name == name)
    }

    fn fresh_name(&mut self, base: &str, outer_params: &[ast::OpParam], extra_lets: &[Vec<ast::Unit>]) -> Arc<str> {
        loop {
            let cand: Arc<str> = Arc::from(format!("$subexpr_{base}_{}", self.fresh_id));
            self.fresh_id += 1;
            if !self.name_collides(outer_params, extra_lets, &cand) {
                return cand;
            }
        }
    }

    /// Append lifted parameters `new_params` whose scope covers `extra_lets`
    /// and `body`. Any parameter whose name collides with an enclosing `LET`
    /// definition or earlier parameter is alpha-renamed to a fresh synthetic
    /// identifier in `new_params`, `extra_lets`, and `body` so wrapping
    /// `self.lets` inside the synthetic `OpDef` can never capture it.
    fn push_params(
        &mut self,
        outer_params: &[ast::OpParam],
        mut new_params: Vec<ast::OpDecl>,
        body: &mut ast::Expr,
        extra_lets: &mut [Vec<ast::Unit>],
    ) {
        let mut renames: BTreeMap<Arc<str>, Arc<str>> = BTreeMap::new();
        for p in &mut new_params {
            if self.name_collides(outer_params, extra_lets, &p.name.name) {
                let fresh = self.fresh_name(&p.name.name, outer_params, extra_lets);
                renames.insert(p.name.name.clone(), fresh.clone());
                p.name.name = fresh;
            }
        }
        if !renames.is_empty() {
            let mut cur_map = Cow::Borrowed(&renames);
            for defs in extra_lets.iter_mut() {
                rename_let_defs(defs, &mut cur_map);
            }
            rename_expr(body, &cur_map);
        }
        self.params.extend(new_params);
    }
}

impl Program {
    /// The definition denoting subexpression `path` of definition `d` (`d`
    /// itself for an empty path or only `!:`), and the extra arguments the
    /// reference passes to it (after `d`'s own arguments).
    pub(super) fn select(
        &mut self,
        env: &mut Env,
        d: DefId,
        path: &[ast::Selector],
        op_arg: bool,
        span: Span,
    ) -> Result<(DefId, Vec<ast::Expr>), ()> {
        // Keep `SelKey::Colon` only where `!:` actually changes `navigate`'s
        // `after_opsel` state before a `Label` (trailing or redundant `!:` are
        // no-ops and share the same synthetic definition).
        let mut key: Vec<SelKey> = Vec::with_capacity(path.len());
        let mut after_opsel = false;
        let mut pending_colon = false;
        for s in path {
            match s {
                ast::Selector::Colon => {
                    if !after_opsel {
                        pending_colon = true;
                    }
                    after_opsel = true;
                }
                ast::Selector::Label(l, a) => {
                    if pending_colon {
                        key.push(SelKey::Colon);
                        pending_colon = false;
                    }
                    key.push(SelKey::Label(l.name.clone(), a.len()));
                    after_opsel = false;
                }
                _ => {
                    pending_colon = false;
                    after_opsel = true;
                    key.push(match s {
                        ast::Selector::Index(i) => SelKey::Index(*i),
                        ast::Selector::Left => SelKey::Left,
                        ast::Selector::Right => SelKey::Right,
                        ast::Selector::Args(a) => SelKey::Args(a.len()),
                        ast::Selector::At => SelKey::At,
                        ast::Selector::Colon | ast::Selector::Label(..) => unreachable!(),
                    });
                }
            }
        }
        // The selector arguments, in order.
        let sel_args: Vec<ast::Expr> = path
            .iter()
            .flat_map(|s| match s {
                ast::Selector::Args(a) | ast::Selector::Label(_, a) => a.clone(),
                _ => Vec::new(),
            })
            .collect();
        if key.is_empty() {
            return Ok((d, Vec::new()));
        }
        let dname = self.defs[d.idx()].name.clone();
        if self.defs[d.idx()].builtin.is_some() {
            return self.fail(span, format!("cannot select a subexpression of built-in operator `{dname}`"));
        }
        let od = match &self.def_src[d.idx()].unit {
            DefUnit::Op(o) => o.clone(),
            DefUnit::Fn(_) => {
                return self.fail(span, format!("subexpression selectors on function definition `{dname}` are not supported"))
            }
        };
        let sel = match navigate(&od.body, &od.params, path, op_arg) {
            Ok(s) => s,
            Err(msg) => return self.fail(span, format!("in `{dname}!...`: {msg}")),
        };
        if let Some(&sd) = self.subexpr_defs.get(&(d, key.clone())) {
            return Ok((sd, sel_args));
        }
        let mut body = sel.body;
        for defs in sel.lets.into_iter().rev() {
            let s = body.span;
            body = ast::Expr { kind: Box::new(ast::ExprKind::Let { defs, body }), span: s };
        }
        let mut name = dname.to_string();
        for k in &key {
            match k {
                SelKey::Index(i) => name.push_str(&format!("!{i}")),
                SelKey::Left => name.push_str("!<<"),
                SelKey::Right => name.push_str("!>>"),
                SelKey::Args(_) => name.push_str("!(..)"),
                SelKey::At => name.push_str("!@"),
                SelKey::Colon => name.push_str("!:"),
                SelKey::Label(l, _) => name.push_str(&format!("!{l}")),
            }
        }
        let name: Arc<str> = Arc::from(name);
        let (ctx, module, state) = {
            let src = &self.def_src[d.idx()];
            let st = if src.state == DefState::Local { DefState::Local } else { DefState::Unresolved };
            (src.ctx, src.module, st)
        };
        let mut params = od.params.clone();
        params.extend(sel.params);
        let unit = DefUnit::Op(ast::OpDef {
            name: ast::Ident { name: name.clone(), span: od.name.span },
            params,
            body,
            local: od.local,
            span: od.span,
        });
        let sd = self.new_def(name, None, od.span, DefSrc { ctx, module, unit: unit.clone(), state });
        self.subexpr_defs.insert((d, key), sd);
        if state == DefState::Local {
            // Like the LET definition it is part of, resolve it in the enclosing
            // environment (TLA+ forbids shadowing, so the names visible at the
            // reference site include those visible at the definition).
            self.fill_def(env, sd, &unit, Vec::new())?;
        }
        Ok((sd, sel_args))
    }
}

fn strip_labels(mut e: &ast::Expr) -> &ast::Expr {
    while let ast::ExprKind::Label { body, .. } = &*e.kind {
        e = body;
    }
    e
}

fn tuple(es: &[ast::Expr], span: Span) -> ast::Expr {
    ast::Expr { kind: Box::new(ast::ExprKind::Tuple(es.to_vec())), span }
}

/// The bound identifiers and body of a binding construct (or LAMBDA).
fn binder(e: &ast::Expr) -> Option<(Vec<ast::Ident>, &ast::Expr)> {
    use ast::ExprKind as A;
    let vars = |bs: &[ast::Bound]| -> Vec<ast::Ident> {
        bs.iter()
            .flat_map(|b| match &b.vars {
                ast::BoundVars::Many(v) | ast::BoundVars::Tuple(v) => v.clone(),
            })
            .collect()
    };
    Some(match &*e.kind {
        A::Quant { bounds, body, .. } | A::FnConstruct { bounds, body } => (vars(bounds), body),
        A::SetMap { expr, bounds } => (vars(bounds), expr),
        A::SetFilter { bound, pred } => (vars(std::slice::from_ref(bound)), pred),
        A::Choose { vars: v, body, .. } => (
            match v {
                ast::BoundVars::Many(v) | ast::BoundVars::Tuple(v) => v.clone(),
            },
            body,
        ),
        A::QuantUnbounded { vars, body, .. } | A::TemporalQuant { vars, body, .. } | A::Lambda { params: vars, body } => {
            (vars.clone(), body)
        }
        _ => return None,
    })
}

/// The operands `!1`, `!2`, ... of an expression (SANY's argument lists),
/// or an error.
fn operands(e: &ast::Expr) -> Result<Vec<ast::Expr>, String> {
    use ast::ExprKind as A;
    Ok(match &*e.kind {
        A::And(es) | A::Or(es) | A::Tuple(es) | A::SetEnum(es) => es.clone(),
        A::OpAppl { args, .. } => args.clone(),
        A::If { cond, then, els } => vec![cond.clone(), then.clone(), els.clone()],
        // `f[a, b]` is `f[<<a, b>>]`.
        A::FnApp { func, args } if args.len() == 1 => vec![func.clone(), args[0].clone()],
        A::FnApp { func, args } => vec![func.clone(), tuple(args, e.span)],
        A::FnSet { domain, range } => vec![domain.clone(), range.clone()],
        A::Record(fs) | A::RecordSet(fs) => fs.iter().map(|(_, v)| v.clone()).collect(),
        A::Field { record, field } => {
            vec![record.clone(), ast::Expr { kind: Box::new(A::Str(field.name.clone())), span: field.span }]
        }
        A::BoxAction { action, sub } | A::AngleAction { action, sub } => vec![action.clone(), sub.clone()],
        A::Fairness { sub, action, .. } => vec![sub.clone(), action.clone()],
        // The bounds of a binding construct.
        A::Quant { bounds, .. } | A::FnConstruct { bounds, .. } | A::SetMap { bounds, .. } => {
            bounds.iter().map(|b| b.set.clone()).collect()
        }
        A::SetFilter { bound, .. } => vec![bound.set.clone()],
        A::Choose { set: Some(s), .. } => vec![s.clone()],
        A::Num(_) | A::BigNum(_) | A::Decimal(_) | A::Str(_) | A::Bool(_) | A::At => {
            return Err("choosing an operand of a subexpression with no operands".into())
        }
        _ => return Err("this kind of expression has no operands that can be selected".into()),
    })
}

/// SANY's ArgNum: the operand number selected by `!n`, `!<<` or `!>>`.
fn arg_num(sel: &ast::Selector, arity: usize) -> Option<usize> {
    match sel {
        ast::Selector::Index(i) if *i <= arity => Some(*i),
        ast::Selector::Left if arity > 0 => Some(1),
        ast::Selector::Right if arity == 2 => Some(2),
        _ => None,
    }
}

fn sel_name(sel: &ast::Selector) -> String {
    match sel {
        ast::Selector::Index(i) => format!("!{i}"),
        ast::Selector::Left => "!<<".into(),
        ast::Selector::Right => "!>>".into(),
        _ => "!".into(),
    }
}

fn expr_params(vars: Vec<ast::Ident>) -> impl Iterator<Item = ast::OpDecl> {
    vars.into_iter().map(|name| ast::OpDecl { name, arity: 0 })
}

/// Follow a selector path inside a definition body.
///
/// A reference used as an operator argument (`Op3(D!lab!@, ...)`) gives no
/// arguments to its selectors: the identifiers they would bind still
/// become parameters of the selected subexpression.
fn navigate(body: &ast::Expr, outer_params: &[ast::OpParam], path: &[ast::Selector], op_arg: bool) -> Result<Selected, String> {
    use ast::ExprKind as A;
    let mut out = Selected { body: body.clone(), params: Vec::new(), lets: Vec::new(), fresh_id: 0 };
    let mut i = 0;
    // After an operand selector or `!:`, a name selects an operator defined
    // in the LET at hand (if any) rather than a label.
    let mut after_opsel = false;
    while i < path.len() {
        let sel = &path[i];
        let cur = strip_labels(&out.body).clone();
        let prev_opsel = std::mem::replace(&mut after_opsel, !matches!(sel, ast::Selector::Label(..)));
        match sel {
            ast::Selector::Colon => {}
            ast::Selector::At => {
                if !op_arg {
                    return Err("`!@` (an operator) can only be used as an operator argument".into());
                }
                let Some((vars, body)) = binder(&cur) else {
                    return Err("`!@` selects the body of a binding construct or LAMBDA".into());
                };
                let mut body = body.clone();
                out.push_params(outer_params, expr_params(vars).collect(), &mut body, &mut []);
                out.body = body;
            }
            ast::Selector::Index(_) | ast::Selector::Left | ast::Selector::Right => match &*cur.kind {
                A::Let { defs, body } => {
                    if arg_num(sel, 1) != Some(1) {
                        return Err("a LET/IN expression has only one operand".into());
                    }
                    out.lets.push(defs.clone());
                    out.body = body.clone();
                }
                A::Case { arms, other } => {
                    // `!i!j`: arm i, then its guard (j = 1) or value (j = 2).
                    let n = arms.len() + other.is_some() as usize;
                    let a = arg_num(sel, n).ok_or_else(|| format!("`{}` is out of range ({n} CASE arm(s))", sel_name(sel)))?;
                    let Some(next) = path.get(i + 1) else {
                        return Err("a subexpression of CASE must have the form !i!j".into());
                    };
                    let j = arg_num(next, 2).ok_or("the second selector of a CASE subexpression must select one of two operands")?;
                    i += 1;
                    out.body = match (arms.get(a - 1), j) {
                        (Some((g, _)), 1) => g.clone(),
                        (Some((_, v)), _) => v.clone(),
                        (None, 1) => return Err("selecting OTHER in a CASE expression".into()),
                        (None, _) => other.clone().expect("arm index checked"),
                    };
                }
                A::Except { base, updates } => {
                    let n = 1 + updates.len();
                    match arg_num(sel, n) {
                        Some(1) => out.body = base.clone(),
                        Some(_) => return Err("selecting a subexpression of an EXCEPT is not yet implemented".into()),
                        None => return Err(format!("`{}` is out of range (the expression has {n} operand(s))", sel_name(sel))),
                    }
                }
                _ => {
                    let ops = operands(&cur)?;
                    let n = ops.len();
                    let a = arg_num(sel, n)
                        .ok_or_else(|| format!("`{}` is out of range (the expression has {n} operand(s))", sel_name(sel)))?;
                    out.body = ops[a - 1].clone();
                }
            },
            ast::Selector::Args(args) => {
                let Some((vars, body)) = binder(&cur) else {
                    return Err("`!(...)` selects the body of a binding construct or LAMBDA".into());
                };
                if vars.len() != args.len() {
                    return Err(format!(
                        "selector with {} argument(s) used for an expression with {} bound identifier(s)",
                        args.len(),
                        vars.len()
                    ));
                }
                let mut body = body.clone();
                out.push_params(outer_params, expr_params(vars).collect(), &mut body, &mut []);
                out.body = body;
            }
            ast::Selector::Label(l, args) if prev_opsel && let_def(&cur, &l.name).is_some() => {
                let A::Let { defs, .. } = &*cur.kind else { unreachable!() };
                let (idx, def) = let_def(&cur, &l.name).expect("checked");
                match def {
                    LetDef::Op(od) => {
                        if !(op_arg && args.is_empty()) && args.len() != od.params.len() {
                            return Err(format!("`{}` takes {} argument(s), {} given", l.name, od.params.len(), args.len()));
                        }
                        let visible = visible_let_defs(defs, idx, false);
                        if !visible.is_empty() {
                            out.lets.push(visible);
                        }
                        let mut body = od.body.clone();
                        out.push_params(outer_params, od.params.clone(), &mut body, &mut []);
                        out.body = body;
                    }
                    LetDef::Fn(fd) => {
                        if !args.is_empty() {
                            return Err(format!("`{}` takes 0 argument(s), {} given", l.name, args.len()));
                        }
                        let visible = visible_let_defs(defs, idx, true);
                        if !visible.is_empty() {
                            out.lets.push(visible);
                        }
                        let has_more = path[i + 1..].iter().any(|s| !matches!(s, ast::Selector::Colon));
                        out.body = if has_more {
                            ast::Expr { kind: Box::new(A::FnConstruct { bounds: fd.bounds.clone(), body: fd.body.clone() }), span: fd.span }
                        } else {
                            ast::Expr {
                                kind: Box::new(A::OpAppl { prefix: Vec::new(), name: fd.name.clone(), args: Vec::new() }),
                                span: fd.span,
                            }
                        };
                    }
                }
            }
            ast::Selector::Label(l, args) => {
                let mut lets = Vec::new();
                let Some((params, mut body)) = find_label(&out.body.clone(), &l.name, &mut lets) else {
                    return Err(format!("label `{}` not found", l.name));
                };
                if !(op_arg && args.is_empty()) && params.len() != args.len() {
                    return Err(format!("label `{}` has {} parameter(s), {} argument(s) given", l.name, params.len(), args.len()));
                }
                out.push_params(outer_params, expr_params(params).collect(), &mut body, &mut lets);
                out.lets.extend(lets);
                out.body = body;
            }
        }
        i += 1;
    }
    Ok(out)
}

enum LetDef<'e> {
    Op(&'e ast::OpDef),
    Fn(&'e ast::FnDef),
}

/// The operator or function definition `name` of LET expression `e`, paired
/// with its index in `defs`.
fn let_def<'e>(e: &'e ast::Expr, name: &str) -> Option<(usize, LetDef<'e>)> {
    let ast::ExprKind::Let { defs, .. } = &*e.kind else { return None };
    defs.iter().enumerate().find_map(|(idx, d)| match d {
        ast::Unit::OpDef(od) if &*od.name.name == name => Some((idx, LetDef::Op(od))),
        ast::Unit::FnDef(fd) if &*fd.name.name == name => Some((idx, LetDef::Fn(fd))),
        _ => None,
    })
}

/// The prefix of a `LET` block's definitions visible when evaluating the
/// definition at `idx`: everything before `idx` (plus `idx` itself when
/// `include_self` is true, e.g. for `FnDef`), extended transitively to include
/// the definitions of any `RECURSIVE` declarations within that prefix.
fn visible_let_defs(defs: &[ast::Unit], idx: usize, include_self: bool) -> Vec<ast::Unit> {
    let mut end = if include_self { idx + 1 } else { idx };
    let mut i = 0;
    while i < end {
        if let ast::Unit::Recursive(decls) = &defs[i] {
            for decl in decls {
                if let Some(def_idx) = defs.iter().position(|u| match u {
                    ast::Unit::OpDef(od) => od.name.name == decl.name.name,
                    ast::Unit::FnDef(fd) => fd.name.name == decl.name.name,
                    _ => false,
                }) {
                    end = end.max(def_idx + 1);
                }
            }
        }
        i += 1;
    }
    defs[..end].to_vec()
}

fn unit_binds_name(u: &ast::Unit, name: &str) -> bool {
    match u {
        ast::Unit::OpDef(od) => &*od.name.name == name,
        ast::Unit::FnDef(fd) => &*fd.name.name == name,
        ast::Unit::Recursive(decls) => decls.iter().any(|d| &*d.name.name == name),
        ast::Unit::Instance(inst) => inst.name.as_ref().is_some_and(|n| &*n.name == name),
        ast::Unit::Constants(decls) => decls.iter().any(|d| &*d.name.name == name),
        ast::Unit::Variables(ids) => ids.iter().any(|id| &*id.name == name),
        ast::Unit::Assume { name: Some(n), .. } | ast::Unit::Theorem { name: n, .. } => &*n.name == name,
        ast::Unit::Assume { name: None, .. } | ast::Unit::Module(_) => false,
    }
}

fn bound_var_names(vars: &ast::BoundVars) -> impl Iterator<Item = &str> {
    let ids = match vars {
        ast::BoundVars::Many(v) | ast::BoundVars::Tuple(v) => v,
    };
    ids.iter().map(|id| &*id.name)
}

fn drop_bound<'a>(map: &'a BTreeMap<Arc<str>, Arc<str>>, names: impl Iterator<Item = &'a str>) -> Cow<'a, BTreeMap<Arc<str>, Arc<str>>> {
    let mut out: Option<BTreeMap<Arc<str>, Arc<str>>> = None;
    for n in names {
        if map.contains_key(n) {
            out.get_or_insert_with(|| map.clone()).remove(n);
        }
    }
    match out {
        Some(m) => Cow::Owned(m),
        None => Cow::Borrowed(map),
    }
}

fn remove_name(map: &mut Cow<'_, BTreeMap<Arc<str>, Arc<str>>>, name: &str) {
    if map.contains_key(name) {
        map.to_mut().remove(name);
    }
}

/// Capture-avoiding identifier renaming across a `LET` block's definitions in
/// sequential scoping order, updating `map` with the names bound by `defs`.
fn rename_let_defs(defs: &mut [ast::Unit], map: &mut Cow<'_, BTreeMap<Arc<str>, Arc<str>>>) {
    for u in defs {
        if map.is_empty() {
            return;
        }
        match u {
            ast::Unit::Recursive(decls) => {
                for d in decls {
                    remove_name(map, &d.name.name);
                }
            }
            ast::Unit::OpDef(od) => {
                let inner = drop_bound(map, od.params.iter().map(|p| &*p.name.name));
                rename_expr(&mut od.body, &inner);
                remove_name(map, &od.name.name);
            }
            ast::Unit::FnDef(fd) => {
                for b in &mut fd.bounds {
                    rename_expr(&mut b.set, map);
                }
                remove_name(map, &fd.name.name);
                let inner = drop_bound(map, fd.bounds.iter().flat_map(|b| bound_var_names(&b.vars)));
                rename_expr(&mut fd.body, &inner);
            }
            ast::Unit::Instance(inst) => {
                let inner = drop_bound(map, inst.params.iter().map(|p| &*p.name.name));
                for (_, val) in &mut inst.substs {
                    rename_expr(val, &inner);
                }
                // Preserve implicit `WITH old <- old` substitutions for any
                // renamed parameter not already bound explicitly.
                for (old, new_name) in inner.iter() {
                    if !inst.substs.iter().any(|(lhs, _)| lhs.name == *old) {
                        inst.substs.push((
                            ast::Ident { name: old.clone(), span: inst.span },
                            ast::Expr {
                                kind: Box::new(ast::ExprKind::OpAppl {
                                    prefix: Vec::new(),
                                    name: ast::Ident { name: new_name.clone(), span: inst.span },
                                    args: Vec::new(),
                                }),
                                span: inst.span,
                            },
                        ));
                    }
                }
                if let Some(n) = &inst.name {
                    remove_name(map, &n.name);
                }
            }
            ast::Unit::Constants(decls) => {
                for d in decls {
                    remove_name(map, &d.name.name);
                }
            }
            ast::Unit::Variables(ids) => {
                for id in ids {
                    remove_name(map, &id.name);
                }
            }
            ast::Unit::Assume { name, body, .. } => {
                rename_expr(body, map);
                if let Some(n) = name {
                    remove_name(map, &n.name);
                }
            }
            ast::Unit::Theorem { name, body, .. } => {
                rename_expr(body, map);
                remove_name(map, &name.name);
            }
            ast::Unit::Module(_) => {}
        }
    }
}

/// Capture-avoiding renaming of free identifier references in `e`.
///
/// Exhaustively traverses every `ast::ExprKind` variant so no expression or
/// bound-set position can be skipped.
fn rename_expr(e: &mut ast::Expr, map: &BTreeMap<Arc<str>, Arc<str>>) {
    use ast::ExprKind as A;
    if map.is_empty() {
        return;
    }
    match &mut *e.kind {
        A::Num(_) | A::BigNum(_) | A::Decimal(_) | A::Str(_) | A::Bool(_) | A::At => {}
        A::OpAppl { prefix, name, args } => {
            for p in prefix.iter_mut() {
                for a in &mut p.args {
                    rename_expr(a, map);
                }
            }
            if prefix.is_empty() {
                if let Some(new_name) = map.get(&name.name) {
                    name.name = new_name.clone();
                }
            }
            for a in args {
                rename_expr(a, map);
            }
        }
        A::Subexpr { base, path } => {
            rename_expr(base, map);
            for sel in path {
                match sel {
                    ast::Selector::Args(es) | ast::Selector::Label(_, es) => {
                        for x in es {
                            rename_expr(x, map);
                        }
                    }
                    ast::Selector::Index(_) | ast::Selector::Left | ast::Selector::Right | ast::Selector::At | ast::Selector::Colon => {}
                }
            }
        }
        A::Label { name: _, params, body } => {
            for p in params {
                if let Some(new_name) = map.get(&p.name) {
                    p.name = new_name.clone();
                }
            }
            rename_expr(body, map);
        }
        A::Lambda { params, body } => {
            let inner = drop_bound(map, params.iter().map(|p| &*p.name));
            rename_expr(body, &inner);
        }
        A::And(es) | A::Or(es) | A::SetEnum(es) | A::Tuple(es) => {
            for x in es {
                rename_expr(x, map);
            }
        }
        A::Quant { kind: _, bounds, body } | A::FnConstruct { bounds, body } => {
            for b in bounds.iter_mut() {
                rename_expr(&mut b.set, map);
            }
            let inner = drop_bound(map, bounds.iter().flat_map(|b| bound_var_names(&b.vars)));
            rename_expr(body, &inner);
        }
        A::QuantUnbounded { kind: _, vars, body } | A::TemporalQuant { kind: _, vars, body } => {
            let inner = drop_bound(map, vars.iter().map(|v| &*v.name));
            rename_expr(body, &inner);
        }
        A::Choose { vars, set, body } => {
            if let Some(s) = set {
                rename_expr(s, map);
            }
            let inner = drop_bound(map, bound_var_names(vars));
            rename_expr(body, &inner);
        }
        A::If { cond, then, els } => {
            rename_expr(cond, map);
            rename_expr(then, map);
            rename_expr(els, map);
        }
        A::Case { arms, other } => {
            for (g, v) in arms {
                rename_expr(g, map);
                rename_expr(v, map);
            }
            if let Some(o) = other {
                rename_expr(o, map);
            }
        }
        A::Let { defs, body } => {
            let mut inner = Cow::Borrowed(map);
            rename_let_defs(defs, &mut inner);
            rename_expr(body, &inner);
        }
        A::SetFilter { bound, pred } => {
            rename_expr(&mut bound.set, map);
            let inner = drop_bound(map, bound_var_names(&bound.vars));
            rename_expr(pred, &inner);
        }
        A::SetMap { expr, bounds } => {
            for b in bounds.iter_mut() {
                rename_expr(&mut b.set, map);
            }
            let inner = drop_bound(map, bounds.iter().flat_map(|b| bound_var_names(&b.vars)));
            rename_expr(expr, &inner);
        }
        A::FnApp { func, args } => {
            rename_expr(func, map);
            for a in args {
                rename_expr(a, map);
            }
        }
        A::FnSet { domain, range } => {
            rename_expr(domain, map);
            rename_expr(range, map);
        }
        A::Record(fs) | A::RecordSet(fs) => {
            for (_, v) in fs {
                rename_expr(v, map);
            }
        }
        A::Field { record, field: _ } => rename_expr(record, map),
        A::Except { base, updates } => {
            rename_expr(base, map);
            for (keys, v) in updates {
                for k in keys {
                    match k {
                        ast::ExceptKey::Field(_) => {}
                        ast::ExceptKey::Index(ix) => {
                            for x in ix {
                                rename_expr(x, map);
                            }
                        }
                    }
                }
                rename_expr(v, map);
            }
        }
        A::BoxAction { action, sub } | A::AngleAction { action, sub } => {
            rename_expr(action, map);
            rename_expr(sub, map);
        }
        A::Fairness { kind: _, sub, action } => {
            rename_expr(sub, map);
            rename_expr(action, map);
        }
    }
}

/// Pre-order search for label `name` (not inside LET definitions, nor
/// inside other labels: nested labels are selected through their outer
/// label). Returns the label's parameters and body; `lets` receives the
/// definitions of the LETs on the way.
fn find_label(e: &ast::Expr, name: &str, lets: &mut Vec<Vec<ast::Unit>>) -> Option<(Vec<ast::Ident>, ast::Expr)> {
    use ast::ExprKind as A;
    if let A::Label { name: l, params, body } = &*e.kind {
        if &*l.name == name {
            return Some((params.clone(), body.clone()));
        }
        return None;
    }
    if let A::Let { defs, body } = &*e.kind {
        lets.push(defs.clone());
        let r = find_label(body, name, lets);
        if r.is_none() {
            lets.pop();
        }
        return r;
    }
    let mut found = None;
    ast::each_child(e, &mut |k| {
        if found.is_none() {
            found = find_label(k, name, lets);
        }
    });
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(name: &str) -> ast::Ident {
        ast::Ident { name: Arc::from(name), span: Span::default() }
    }

    fn var(name: &str) -> ast::Expr {
        ast::Expr { kind: Box::new(ast::ExprKind::OpAppl { prefix: Vec::new(), name: id(name), args: Vec::new() }), span: Span::default() }
    }

    fn expr(kind: ast::ExprKind) -> ast::Expr {
        ast::Expr { kind: Box::new(kind), span: Span::default() }
    }

    fn count_ident(e: &ast::Expr, target: &str) -> usize {
        let mut n = 0;
        ast::walk(e, &mut |node| {
            if let ast::ExprKind::OpAppl { prefix, name, .. } = &*node.kind {
                if prefix.is_empty() && &*name.name == target {
                    n += 1;
                }
            }
        });
        n
    }

    #[test]
    fn rename_expr_covers_all_variants_and_respects_binders() {
        use ast::ExprKind as A;
        let bound_other = ast::Bound { vars: ast::BoundVars::Many(vec![id("y")]), set: var("x") };
        let bound_shadow = ast::Bound { vars: ast::BoundVars::Tuple(vec![id("x")]), set: var("x") };
        let mut root = expr(A::Tuple(vec![
            expr(A::OpAppl { prefix: vec![ast::NamePrefix { name: id("I"), args: vec![var("x")] }], name: id("x"), args: vec![var("x")] }),
            expr(A::Subexpr {
                base: var("x"),
                path: vec![ast::Selector::Args(vec![var("x")]), ast::Selector::Label(id("L"), vec![var("x")]), ast::Selector::Index(1)],
            }),
            expr(A::Label { name: id("L"), params: vec![id("x")], body: var("x") }),
            expr(A::Lambda { params: vec![id("y")], body: var("x") }),
            expr(A::Lambda { params: vec![id("x")], body: var("x") }),
            expr(A::And(vec![var("x")])),
            expr(A::Or(vec![var("x")])),
            expr(A::SetEnum(vec![var("x")])),
            expr(A::Quant { kind: ast::QuantKind::Forall, bounds: vec![bound_other.clone()], body: var("x") }),
            expr(A::Quant { kind: ast::QuantKind::Exists, bounds: vec![bound_shadow.clone()], body: var("x") }),
            expr(A::QuantUnbounded { kind: ast::QuantKind::Forall, vars: vec![id("x")], body: var("x") }),
            expr(A::TemporalQuant { kind: ast::QuantKind::Exists, vars: vec![id("y")], body: var("x") }),
            expr(A::Choose { vars: ast::BoundVars::Many(vec![id("x")]), set: Some(var("x")), body: var("x") }),
            expr(A::If { cond: var("x"), then: var("x"), els: var("x") }),
            expr(A::Case { arms: vec![(var("x"), var("x"))], other: Some(var("x")) }),
            expr(A::Let {
                defs: vec![
                    ast::Unit::OpDef(ast::OpDef {
                        name: id("A"),
                        params: vec![ast::OpDecl { name: id("y"), arity: 0 }],
                        body: var("x"),
                        local: false,
                        span: Span::default(),
                    }),
                    ast::Unit::FnDef(ast::FnDef {
                        name: id("f"),
                        bounds: vec![bound_shadow.clone()],
                        body: var("x"),
                        local: false,
                        span: Span::default(),
                    }),
                    ast::Unit::OpDef(ast::OpDef { name: id("x"), params: Vec::new(), body: var("x"), local: false, span: Span::default() }),
                ],
                body: var("x"),
            }),
            expr(A::SetFilter { bound: bound_shadow.clone(), pred: var("x") }),
            expr(A::SetMap { expr: var("x"), bounds: vec![bound_other.clone()] }),
            expr(A::FnConstruct { bounds: vec![bound_shadow.clone()], body: var("x") }),
            expr(A::FnApp { func: var("x"), args: vec![var("x")] }),
            expr(A::FnSet { domain: var("x"), range: var("x") }),
            expr(A::Record(vec![(id("x"), var("x"))])),
            expr(A::RecordSet(vec![(id("x"), var("x"))])),
            expr(A::Field { record: var("x"), field: id("x") }),
            expr(A::Except {
                base: var("x"),
                updates: vec![(vec![ast::ExceptKey::Field(id("x")), ast::ExceptKey::Index(vec![var("x")])], var("x"))],
            }),
            expr(A::BoxAction { action: var("x"), sub: var("x") }),
            expr(A::AngleAction { action: var("x"), sub: var("x") }),
            expr(A::Fairness { kind: ast::FairnessKind::Weak, sub: var("x"), action: var("x") }),
        ]));

        let total_before = count_ident(&root, "x");
        let mut map = BTreeMap::new();
        map.insert(Arc::from("x"), Arc::from("$subexpr_x_0"));
        rename_expr(&mut root, &map);

        // Shadowed occurrences (8 total):
        // Lambda(x), Quant(bound_shadow) body, QuantUnbounded(x) body,
        // Choose(x) body, Let FnDef(bound_shadow) body, Let body after `x == ...`,
        // SetFilter(bound_shadow) pred, FnConstruct(bound_shadow) body.
        assert_eq!(count_ident(&root, "x"), 8, "shadowed occurrences must stay `x`");
        assert_eq!(count_ident(&root, "$subexpr_x_0"), total_before - 8, "every free `x` across all ExprKind variants must be renamed");
        // Qualified `I!x` keeps its member name `x` untouched while renaming args.
        let A::Tuple(items) = &*root.kind else { unreachable!() };
        let A::OpAppl { name: qual_name, .. } = &*items[0].kind else { unreachable!() };
        assert_eq!(&*qual_name.name, "x");
        // Label param `L(x)` is renamed in sync with its body.
        let A::Label { params: lparams, .. } = &*items[2].kind else { unreachable!() };
        assert_eq!(&*lparams[0].name, "$subexpr_x_0");
    }
}
