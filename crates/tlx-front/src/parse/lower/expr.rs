//! Lowering of expressions.
//!
//! `expr` is the dispatcher: one arm per tree-sitter node kind, in the same
//! order, and no wildcard over an expression family, so a new kind stays a
//! compile error until it is handled (CODE-03).

use std::sync::Arc;

use tree_sitter::Node;

use super::{decode_string, field, field_kids, kids, number_set_name, Lower};
use crate::ast::*;

impl Lower<'_> {
    /// An operator argument: a bare operator symbol, a LAMBDA, or an expression.
    pub(super) fn op_or_expr(&mut self, n: Node) -> Expr {
        match n.kind() {
            "prefix_op_symbol" | "infix_op_symbol" | "postfix_op_symbol" => {
                let name = self.sym_ident(n);
                self.appl(n, name, vec![])
            }
            "lambda" => self.lambda(n),
            _ => self.expr(n),
        }
    }

    pub fn expr(&mut self, n: Node) -> Expr {
        let ks = || kids(n);
        match n.kind() {
            // ---- literals
            "nat_number" => self.number(n, self.text(n), 10),
            "real_number" => self.mk(n, ExprKind::Decimal(Arc::from(self.text(n)))),
            "binary_number" | "octal_number" | "hex_number" => self.radix_number(n),
            "string" => self.string(n),
            "boolean" => self.mk(n, ExprKind::Bool(self.text(n) == "TRUE")),
            "string_set" => self.appl(n, self.named_ident("STRING", n), vec![]),
            "boolean_set" => self.appl(n, self.named_ident("BOOLEAN", n), vec![]),
            k if number_set_name(k).is_some() => self.appl(n, self.named_ident(number_set_name(k).unwrap(), n), vec![]),

            // ---- transparent wrappers
            "parentheses" => match ks().into_iter().next() {
                Some(inner) => self.expr(inner),
                None => self.err_expr(n, "empty parentheses"),
            },
            "label" => self.label(n),

            // ---- names and application
            "identifier_ref" => self.appl(n, self.ident(n), vec![]),
            "bound_op" => {
                let (name, args) = self.bound_op_parts(n);
                self.appl(n, name, args)
            }
            "bound_nonfix_op" => self.bound_nonfix_op(n),
            "prefixed_op" => self.prefixed_op(n),
            "subexpression" => self.subexpression(n),
            // A proof step name (`<1>a`), only meaningful in proofs.
            "proof_step_ref" => self.appl(n, self.named_ident(&self.text(n).replace(char::is_whitespace, ""), n), vec![]),
            "bound_prefix_op" => {
                self.check_precedence(n);
                let Some(sym) = field(n, "symbol") else {
                    return self.err_expr(n, "prefix operator without a symbol");
                };
                let name = self.sym_ident(sym);
                let arg = self.field_expr(n, "rhs");
                self.appl(n, name, vec![arg])
            }
            "bound_infix_op" => {
                self.check_precedence(n);
                self.bound_infix_op(n)
            }
            "bound_postfix_op" => {
                self.check_precedence(n);
                let Some(sym) = field(n, "symbol") else {
                    return self.err_expr(n, "postfix operator without a symbol");
                };
                let name = self.sym_ident(sym);
                if let Some(lhs) = field(n, "lhs") {
                    if let Some((p, x)) = super::prec::nonfix_prefix(lhs) {
                        if super::prec::prefix_looser(p, &name.name, true) {
                            // `~(x)'` is `~((x)')` (SANY).
                            let arg = self.expr(x);
                            let inner = self.appl(n, name, vec![arg]);
                            let pname = self.named_ident(p, lhs);
                            return self.appl(n, pname, vec![inner]);
                        }
                    }
                }
                let arg = self.field_expr(n, "lhs");
                self.appl(n, name, vec![arg])
            }

            // ---- logic
            "conj_list" | "disj_list" => {
                let is_and = n.kind() == "conj_list";
                let items: Vec<Node> = ks()
                    .into_iter()
                    .filter_map(|item| kids(item).into_iter().find(|k| k.kind() != "bullet_conj" && k.kind() != "bullet_disj"))
                    .collect();
                self.junction(n, is_and, &items)
            }
            "bounded_quantification" => self.bounded_quant(n),
            "unbounded_quantification" => self.unbounded_quant(n),
            "choose" => self.choose(n),

            // ---- control
            "if_then_else" => {
                let cond = self.field_expr(n, "if");
                let then = self.field_expr(n, "then");
                let els = self.field_expr(n, "else");
                self.mk(n, ExprKind::If { cond, then, els })
            }
            "case" => self.case(n),
            "let_in" => self.let_expr(n),

            // ---- sets
            "finite_set_literal" => {
                let elems = ks().into_iter().map(|e| self.expr(e)).collect();
                self.mk(n, ExprKind::SetEnum(elems))
            }
            "set_filter" => self.set_filter(n),
            "set_map" => self.set_map(n),

            // ---- functions, tuples, records
            "tuple_literal" => self.tuple(n),
            "function_literal" => self.function_literal(n),
            "function_evaluation" => self.function_evaluation(n),
            "set_of_functions" => self.set_of_functions(n),
            "record_literal" | "set_of_records" => self.record(n),
            "record_value" => self.record_value(n),
            "except" => self.except(n),
            "prev_func_val" => self.mk(n, ExprKind::At),

            // ---- actions / temporal
            "step_expr_or_stutter" | "step_expr_no_stutter" => self.step_expr(n),
            "fairness" => {
                let kind = match n.child(0).map(|c| c.kind()) {
                    Some("SF_") => FairnessKind::Strong,
                    _ => FairnessKind::Weak,
                };
                let parts = ks();
                let [s, a] = parts.as_slice() else {
                    return self.err_expr(n, "malformed fairness expression");
                };
                let sub = self.subscript(*s);
                let action = self.expr(*a);
                self.mk(n, ExprKind::Fairness { kind, sub, action })
            }

            // Operator symbols / LAMBDA can only appear as operator arguments,
            // but accept them wherever the grammar produced them.
            "prefix_op_symbol" | "infix_op_symbol" | "postfix_op_symbol" | "lambda" => self.op_or_expr(n),

            k => self.err_expr(n, format!("unsupported expression `{k}`")),
        }
    }

    /// Apply `wrap` (a function application or record field access) to operand `x`. Like SANY (where `[` and `.` bind tighter
    /// than any prefix operator), `~(a).f` is `~((a).f)`: tree-sitter makes
    /// the prefix operator the operand when its own operand is parenthesized.
    fn postfix_operand(&mut self, x: Node, wrap: &mut dyn FnMut(&mut Self, Expr) -> Expr) -> Expr {
        if let Some((p, operand)) = super::prec::nonfix_prefix(x) {
            let inner = self.postfix_operand(operand, wrap);
            let pname = self.named_ident(p, x);
            return self.appl(x, pname, vec![inner]);
        }
        if x.kind() == "bound_prefix_op" {
            if let (Some(sym), Some(rhs)) = (field(x, "symbol"), field(x, "rhs")) {
                let name = self.sym_ident(sym);
                let inner = self.postfix_operand(rhs, wrap);
                return self.appl(x, name, vec![inner]);
            }
        }
        let e = self.expr(x);
        wrap(self, e)
    }

    // ---------------------------------------------------------------- binders

    fn bound_vars(&mut self, intro: &[Node]) -> BoundVars {
        if let [t] = intro {
            if t.kind() == "tuple_of_identifiers" {
                let ids = kids(*t).into_iter().filter(|k| k.kind() == "identifier").map(|i| self.ident(i)).collect();
                return BoundVars::Tuple(ids);
            }
        }
        BoundVars::Many(intro.iter().map(|i| self.ident(*i)).collect())
    }

    /// `quantifier_bound`: `x, y \in S` or `<<x, y>> \in S`.
    pub(super) fn bound(&mut self, n: Node) -> Bound {
        let intro = field_kids(n, "intro");
        let vars = self.bound_vars(&intro);
        let set = match field(n, "set") {
            Some(s) => self.expr(s),
            None => self.err_expr(n, "bound without a set"),
        };
        Bound { vars, set }
    }

    // ----------------------------------------------------------------- pieces

    fn field_expr(&mut self, n: Node, name: &str) -> Expr {
        match field(n, name) {
            Some(e) => self.expr(e),
            None => self.err_expr(n, format!("missing `{name}` in {}", n.kind())),
        }
    }

    fn number(&mut self, n: Node, digits: &str, radix: u32) -> Expr {
        match i128::from_str_radix(digits, radix) {
            Ok(v) => self.mk(n, ExprKind::Num(v)),
            Err(_) => match decimal_literal(digits, radix) {
                Some(v) => self.mk(n, ExprKind::BigNum(Arc::from(v))),
                None => self.err_expr(n, format!("number literal `{}` out of range", self.text(n))),
            },
        }
    }

    /// `\b...`, `\o...`, `\h...` number literals.
    fn radix_number(&mut self, n: Node) -> Expr {
        let radix = match n.kind() {
            "binary_number" => 2,
            "octal_number" => 8,
            _ => 16,
        };
        match kids(n).into_iter().find(|k| k.kind() == "value") {
            Some(v) => self.number(n, self.text(v), radix),
            None => self.err_expr(n, "malformed number literal"),
        }
    }

    fn string(&mut self, n: Node) -> Expr {
        let (out, bad) = decode_string(self.text(n));
        if let Some(o) = bad {
            self.err(n, format!("unknown string escape `\\{o}`"));
        }
        self.mk(n, ExprKind::Str(Arc::from(out)))
    }

    fn label(&mut self, n: Node) -> Expr {
        let name = match field(n, "name") {
            Some(nm) if nm.kind() == "identifier" => self.ident(nm),
            Some(nm) => match field(nm, "name") {
                Some(i) => self.ident(i),
                None => self.ident(nm),
            },
            None => self.named_ident("<label>", n),
        };
        let params = field_kids(n, "parameter").into_iter().map(|p| self.ident(p)).collect();
        let body = self.field_expr(n, "expression");
        self.mk(n, ExprKind::Label { name, params, body })
    }

    // -------------------------------------------------------------- operators

    /// Name and arguments of a `bound_op` (`F(a, b)`).
    pub(super) fn bound_op_parts(&mut self, n: Node) -> (Ident, Vec<Expr>) {
        let name = self.name_field(n);
        let args = field_kids(n, "parameter").into_iter().map(|a| self.op_or_expr(a)).collect();
        (name, args)
    }

    /// `bound_nonfix_op`: an operator symbol applied in prefix form (`+(a, b)`).
    fn bound_nonfix_op(&mut self, n: Node) -> Expr {
        let Some(sym) = field(n, "symbol") else {
            return self.err_expr(n, "operator application without a symbol");
        };
        let operands: Vec<Node> = kids(n).into_iter().filter(|k| *k != sym).collect();
        match kids(sym).first().map(|k| k.kind()) {
            Some("land") => return self.junction(n, true, &operands),
            Some("lor") => return self.junction(n, false, &operands),
            _ => {}
        }
        let name = self.sym_ident(sym);
        let args = operands.into_iter().map(|a| self.expr(a)).collect();
        self.appl(n, name, args)
    }

    fn bound_infix_op(&mut self, n: Node) -> Expr {
        let Some(sym) = field(n, "symbol") else {
            return self.err_expr(n, "infix operator without a symbol");
        };
        let (Some(lhs), Some(rhs)) = (field(n, "lhs"), field(n, "rhs")) else {
            return self.err_expr(n, "infix operator without operands");
        };
        match sym.kind() {
            "land" => self.junction(n, true, &[lhs, rhs]),
            "lor" => self.junction(n, false, &[lhs, rhs]),
            "times" => {
                let name = self.sym_ident(sym);
                let args = product_operands(lhs, rhs).into_iter().map(|o| self.expr(o)).collect();
                self.appl(n, name, args)
            }
            _ => {
                let name = self.sym_ident(sym);
                if let Some((p, x)) = super::prec::nonfix_prefix(lhs) {
                    if super::prec::prefix_looser(p, &name.name, false) {
                        // `~(x) = y` is `~((x) = y)` (SANY).
                        let l = self.expr(x);
                        let r = self.expr(rhs);
                        let inner = self.appl(n, name, vec![l, r]);
                        let pname = self.named_ident(p, lhs);
                        return self.appl(n, pname, vec![inner]);
                    }
                }
                let l = self.expr(lhs);
                let r = self.expr(rhs);
                self.appl(n, name, vec![l, r])
            }
        }
    }

    /// A conjunction (`is_and`) / disjunction of `operands` (not flattened:
    /// subexpression selectors see SANY's structure).
    fn junction(&mut self, n: Node, is_and: bool, operands: &[Node]) -> Expr {
        let out = operands.iter().map(|o| self.expr(*o)).collect();
        self.mk(n, if is_and { ExprKind::And(out) } else { ExprKind::Or(out) })
    }

    // -------------------------------------------------- control and actions

    fn case(&mut self, n: Node) -> Expr {
        let mut arms = Vec::new();
        let mut other = None;
        for k in kids(n) {
            let parts: Vec<Node> = kids(k).into_iter().filter(|p| p.kind() != "case_arrow").collect();
            match (k.kind(), parts.as_slice()) {
                ("case_arm", [p, e]) => {
                    let p = self.expr(*p);
                    let e = self.expr(*e);
                    arms.push((p, e))
                }
                ("other_arm", [e]) => other = Some(self.expr(*e)),
                ("case_box", _) => {}
                _ => self.err(k, "malformed CASE arm"),
            }
        }
        self.mk(n, ExprKind::Case { arms, other })
    }

    /// Subscript `v` of `WF_v(A)`, `SF_v(A)`, `[A]_v` or `<<A>>_v`.
    /// `tree-sitter-tlaplus` lexes a bare word after `_` as `identifier_ref`,
    /// including the reserved Boolean literals `TRUE` and `FALSE` that SANY
    /// accepts as unparenthesized subscripts.
    fn subscript(&mut self, s: Node) -> Expr {
        if s.kind() == "identifier_ref" && self.map.op_at(s.start_byte()).is_none() {
            match self.text(s) {
                "TRUE" => return self.mk(s, ExprKind::Bool(true)),
                "FALSE" => return self.mk(s, ExprKind::Bool(false)),
                _ => {}
            }
        }
        self.expr(s)
    }

    /// `[A]_v` / `<<A>>_v`
    fn step_expr(&mut self, n: Node) -> Expr {
        let parts: Vec<Node> = kids(n).into_iter().filter(|k| k.kind() != "langle_bracket" && k.kind() != "rangle_bracket_sub").collect();
        let [a, s] = parts.as_slice() else {
            return self.err_expr(n, "malformed action expression");
        };
        let action = self.expr(*a);
        let sub = self.subscript(*s);
        if n.kind() == "step_expr_or_stutter" {
            self.mk(n, ExprKind::BoxAction { action, sub })
        } else {
            self.mk(n, ExprKind::AngleAction { action, sub })
        }
    }
}

/// Canonical base-10 text for a numeral whose value exceeds `i128::MAX`.
/// Returns `None` for a digit outside `radix`.
fn decimal_literal(digits: &str, radix: u32) -> Option<String> {
    let mut dec: Vec<u8> = vec![0];
    for ch in digits.chars() {
        let mut carry = ch.to_digit(radix)?;
        for slot in &mut dec {
            let v = u32::from(*slot) * radix + carry;
            *slot = (v % 10) as u8;
            carry = v / 10;
        }
        while carry > 0 {
            dec.push((carry % 10) as u8);
            carry /= 10;
        }
    }
    while dec.len() > 1 && dec.last() == Some(&0) {
        dec.pop();
    }
    Some(dec.iter().rev().map(|d| char::from(b'0' + *d)).collect())
}

/// Operands of an unparenthesized `A \X B \X C`, which is one n-ary product.
/// The grammar is left-associative, so walk down the lhs spine.
fn product_operands<'t>(lhs: Node<'t>, rhs: Node<'t>) -> Vec<Node<'t>> {
    let mut operands = vec![rhs];
    let mut cur = lhs;
    loop {
        let is_times = cur.kind() == "bound_infix_op" && field(cur, "symbol").map(|s| s.kind()) == Some("times");
        if !is_times {
            operands.push(cur);
            break;
        }
        match (field(cur, "lhs"), field(cur, "rhs")) {
            (Some(l), Some(r)) => {
                operands.push(r);
                cur = l;
            }
            _ => {
                operands.push(cur);
                break;
            }
        }
    }
    operands.reverse();
    operands
}

impl Lower<'_> {
    /// `LAMBDA x, y: body`.
    fn lambda(&mut self, n: Node) -> Expr {
        let ks = kids(n);
        let Some((last, ids)) = ks.split_last() else {
            return self.err_expr(n, "empty LAMBDA");
        };
        let params = ids.iter().map(|i| self.ident(*i)).collect();
        let body = self.expr(*last);
        self.mk(n, ExprKind::Lambda { params, body })
    }

    /// `unbounded_quantification`: `\A x, y: body`.
    fn unbounded_quant(&mut self, n: Node) -> Expr {
        let q = field(n, "quantifier");
        let kind = quant_kind(q);
        let temporal = matches!(q.map(|q| q.kind()), Some("temporal_forall" | "temporal_exists"));
        let vars = field_kids(n, "intro").into_iter().map(|i| self.ident(i)).collect();
        let body = self.field_expr(n, "expression");
        if temporal {
            self.mk(n, ExprKind::TemporalQuant { kind, vars, body })
        } else {
            self.mk(n, ExprKind::QuantUnbounded { kind, vars, body })
        }
    }

    /// `bounded_quantification`: `\A x, y \in S: body`.
    fn bounded_quant(&mut self, n: Node) -> Expr {
        let kind = quant_kind(field(n, "quantifier"));
        let bounds = field_kids(n, "bound").into_iter().map(|b| self.bound(b)).collect();
        let body = self.field_expr(n, "expression");
        self.mk(n, ExprKind::Quant { kind, bounds, body })
    }

    /// `CHOOSE x \in S: body`.
    fn choose(&mut self, n: Node) -> Expr {
        let intro = field_kids(n, "intro");
        let vars = self.bound_vars(&intro);
        let set = field(n, "set").map(|s| self.expr(s));
        let body = self.field_expr(n, "expression");
        self.mk(n, ExprKind::Choose { vars, set, body })
    }

    /// `{x \in S : pred}`.
    fn set_filter(&mut self, n: Node) -> Expr {
        let bound = match field(n, "generator") {
            Some(g) => self.bound(g),
            None => Bound { vars: BoundVars::Many(vec![]), set: self.err_expr(n, "set filter without a bound") },
        };
        let pred = self.field_expr(n, "filter");
        self.mk(n, ExprKind::SetFilter { bound, pred })
    }

    /// `{expr : x \in S}`.
    fn set_map(&mut self, n: Node) -> Expr {
        let expr = self.field_expr(n, "map");
        let bounds = field_kids(n, "generator").into_iter().map(|b| self.bound(b)).collect();
        self.mk(n, ExprKind::SetMap { expr, bounds })
    }

    /// `LET defs IN body`.
    fn let_expr(&mut self, n: Node) -> Expr {
        let mut defs = Vec::new();
        for d in field_kids(n, "definitions") {
            match d.kind() {
                "recursive_declaration" => self.unit(d, &mut defs),
                _ => defs.push(self.definition(d, false, self.span(d))),
            }
        }
        let body = self.field_expr(n, "expression");
        self.mk(n, ExprKind::Let { defs, body })
    }

    /// `<<a, b, ...>>`.
    fn tuple(&mut self, n: Node) -> Expr {
        let elems =
            kids(n).into_iter().filter(|k| k.kind() != "langle_bracket" && k.kind() != "rangle_bracket").map(|e| self.expr(e)).collect();
        self.mk(n, ExprKind::Tuple(elems))
    }

    /// `[x \in S |-> e]`
    fn function_literal(&mut self, n: Node) -> Expr {
        let mut bounds = Vec::new();
        let mut body = None;
        for k in kids(n) {
            match k.kind() {
                "quantifier_bound" => bounds.push(self.bound(k)),
                "all_map_to" => {}
                _ => body = Some(self.expr(k)),
            }
        }
        let body = body.unwrap_or_else(|| self.err_expr(n, "function constructor without a body"));
        self.mk(n, ExprKind::FnConstruct { bounds, body })
    }

    /// `f[a, b]`
    fn function_evaluation(&mut self, n: Node) -> Expr {
        let all = kids(n);
        let Some((f, args)) = all.split_first() else {
            return self.err_expr(n, "malformed function application");
        };
        let args: Vec<Expr> = args.iter().map(|a| self.expr(*a)).collect();
        self.postfix_operand(*f, &mut |s, func| s.mk(n, ExprKind::FnApp { func, args: args.clone() }))
    }

    /// `[S -> T]`
    fn set_of_functions(&mut self, n: Node) -> Expr {
        let parts: Vec<Node> = kids(n).into_iter().filter(|k| k.kind() != "maps_to").collect();
        let [d, r] = parts.as_slice() else {
            return self.err_expr(n, "malformed function set");
        };
        let domain = self.expr(*d);
        let range = self.expr(*r);
        self.mk(n, ExprKind::FnSet { domain, range })
    }

    /// `[a |-> e, ...]` / `[a : S, ...]`
    fn record(&mut self, n: Node) -> Expr {
        let parts: Vec<Node> = kids(n).into_iter().filter(|k| k.kind() != "all_map_to").collect();
        if !parts.len().is_multiple_of(2) {
            return self.err_expr(n, "malformed record");
        }
        let fields = parts.chunks(2).map(|c| (self.ident(c[0]), self.expr(c[1]))).collect();
        if n.kind() == "record_literal" {
            self.mk(n, ExprKind::Record(fields))
        } else {
            self.mk(n, ExprKind::RecordSet(fields))
        }
    }

    /// `r.f`
    fn record_value(&mut self, n: Node) -> Expr {
        let parts = kids(n);
        let [r, f] = parts.as_slice() else {
            return self.err_expr(n, "malformed record field access");
        };
        let field = self.ident(*f);
        self.postfix_operand(*r, &mut |s, record| s.mk(n, ExprKind::Field { record, field: field.clone() }))
    }

    /// `[f EXCEPT ![a] = e, ...]`
    fn except(&mut self, n: Node) -> Expr {
        let base = self.field_expr(n, "expr_to_update");
        let mut updates = Vec::new();
        for u in kids(n).into_iter().filter(|k| k.kind() == "except_update") {
            let mut path = Vec::new();
            if let Some(spec) = kids(u).into_iter().find(|k| k.kind() == "except_update_specifier") {
                for step in kids(spec) {
                    match step.kind() {
                        "except_update_record_field" => match kids(step).into_iter().next() {
                            Some(f) => path.push(ExceptKey::Field(self.ident(f))),
                            None => self.err(step, "EXCEPT field without a name"),
                        },
                        "except_update_fn_appl" => {
                            let args = kids(step).into_iter().map(|a| self.expr(a)).collect();
                            path.push(ExceptKey::Index(args))
                        }
                        k => self.err(step, format!("unexpected `{k}` in EXCEPT path")),
                    }
                }
            }
            let val = self.field_expr(u, "new_val");
            updates.push((path, val));
        }
        self.mk(n, ExprKind::Except { base, updates })
    }
}

fn quant_kind(n: Option<Node>) -> QuantKind {
    match n.map(|q| q.kind()) {
        Some("exists") | Some("temporal_exists") => QuantKind::Exists,
        _ => QuantKind::Forall,
    }
}
