//! Iterative, stack-safe Lean renderer for [`RuleIr`].
//!
//! Renders `RuleForm` / `RuleExpr` / `RuleSetPred` directly into a single output
//! `String` using an explicit heap stack, enforcing a byte cap so deep chains
//! render in O(1) call-stack space and O(n) total time.

use std::fmt::Write;

use super::{ExprId, FormId, RuleExpr, RuleForm, RuleIr, RuleSetPred, RuleVar, SetPredId};
use crate::optimize::phase::equiv_sym::GroupMask;

enum Tok {
    Str(&'static str),
    Nat(usize),
    Expr(ExprId),
    Form(FormId),
    SetPred(SetPredId),
}

impl RuleIr {
    pub(in crate::optimize::phase) fn render_form(
        &self,
        id: FormId,
        group_count: usize,
        is_subgroup: bool,
        max_bytes: usize,
    ) -> Option<String> {
        self.render_root(Tok::Form(id), group_count, is_subgroup, max_bytes)
    }

    pub(in crate::optimize::phase) fn render_expr(
        &self,
        id: ExprId,
        group_count: usize,
        is_subgroup: bool,
        max_bytes: usize,
    ) -> Option<String> {
        self.render_root(Tok::Expr(id), group_count, is_subgroup, max_bytes)
    }

    pub(in crate::optimize::phase) fn render_set_pred(
        &self,
        id: SetPredId,
        group_count: usize,
        is_subgroup: bool,
        max_bytes: usize,
    ) -> Option<String> {
        self.render_root(Tok::SetPred(id), group_count, is_subgroup, max_bytes)
    }

    fn render_root(&self, root: Tok, group_count: usize, is_subgroup: bool, max_bytes: usize) -> Option<String> {
        let mut out = String::new();
        let mut stack = vec![root];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => out.push_str(s),
                Tok::Nat(n) => {
                    write!(out, "{n}").unwrap();
                }
                Tok::Form(id) => self.push_form_tokens(id, &mut stack),
                Tok::SetPred(id) => self.push_set_pred_tokens(id, group_count, &mut stack, &mut out),
                Tok::Expr(id) => self.push_expr_tokens(id, group_count, is_subgroup, &mut stack, &mut out),
            }
            if out.len() > max_bytes {
                return None;
            }
        }
        Some(out)
    }

    fn push_form_tokens(&self, id: FormId, stack: &mut Vec<Tok>) {
        match self.form(id) {
            RuleForm::Truth(b) => {
                stack.push(Tok::Str(if *b { "(Form.truth true)" } else { "(Form.truth false)" }));
            }
            RuleForm::OfExpr(e) => push_un(stack, "(Form.ofExpr ", Tok::Expr(*e)),
            RuleForm::Eq(a, b) => push_bin(stack, "(Form.eq ", Tok::Expr(*a), Tok::Expr(*b)),
            RuleForm::Mem(e, s) => push_bin(stack, "(Form.mem ", Tok::Expr(*e), Tok::SetPred(*s)),
            RuleForm::SubsetEq(e, s) => push_bin(stack, "(Form.subsetEq ", Tok::Expr(*e), Tok::SetPred(*s)),
            RuleForm::IsFiniteSet(e) => push_un(stack, "(Form.isFiniteSet ", Tok::Expr(*e)),
            RuleForm::IsABag(e) => push_un(stack, "(Form.isABag ", Tok::Expr(*e)),
            RuleForm::BagIn(a, b) => push_bin(stack, "(Form.bagIn ", Tok::Expr(*a), Tok::Expr(*b)),
            RuleForm::SqSubseteq(a, b) => push_bin(stack, "(Form.sqSubseteq ", Tok::Expr(*a), Tok::Expr(*b)),
            RuleForm::Conj(a, b) => push_bin(stack, "(Form.conj ", Tok::Form(*a), Tok::Form(*b)),
            RuleForm::Disj(a, b) => push_bin(stack, "(Form.disj ", Tok::Form(*a), Tok::Form(*b)),
            RuleForm::Neg(a) => push_un(stack, "(Form.neg ", Tok::Form(*a)),
            RuleForm::Impl(a, b) => push_bin(stack, "(Form.impl ", Tok::Form(*a), Tok::Form(*b)),
            RuleForm::Iff(a, b) => push_bin(stack, "(Form.iff ", Tok::Form(*a), Tok::Form(*b)),
            RuleForm::Ite(c, y, n) => push_tri(stack, "(Form.ite ", Tok::Form(*c), Tok::Form(*y), Tok::Form(*n)),
            RuleForm::LetBind(v, b) => push_bin(stack, "(Form.letBind ", Tok::Expr(*v), Tok::Form(*b)),
            RuleForm::All(d, b) => push_bin(stack, "(Form.all ", Tok::SetPred(*d), Tok::Form(*b)),
            RuleForm::Some(d, b) => push_bin(stack, "(Form.some ", Tok::SetPred(*d), Tok::Form(*b)),
            RuleForm::AtomRel { id, args } => {
                stack.push(Tok::Str("])"));
                push_expr_list(stack, args);
                stack.push(Tok::Str(" ["));
                stack.push(Tok::Nat(*id));
                stack.push(Tok::Str("(Form.atomRel "));
            }
        }
    }

    fn push_set_pred_tokens(&self, id: SetPredId, group_count: usize, stack: &mut Vec<Tok>, out: &mut String) {
        match self.set_pred(id) {
            RuleSetPred::Expr(e) => push_un(stack, "(SetPred.expr ", Tok::Expr(*e)),
            RuleSetPred::AtomPred(aid) => {
                write!(out, "(SetPred.atomPred {aid})").unwrap();
            }
            RuleSetPred::Group(mask) => {
                out.push_str("(SetPred.group ");
                write_group_mask(out, group_count, *mask);
                out.push(')');
            }
            RuleSetPred::Enum(es) => {
                stack.push(Tok::Str("])"));
                push_expr_list(stack, es);
                stack.push(Tok::Str("(SetPred.enum ["));
            }
            RuleSetPred::Cup(a, b) => push_bin(stack, "(SetPred.cup ", Tok::SetPred(*a), Tok::SetPred(*b)),
            RuleSetPred::Cap(a, b) => push_bin(stack, "(SetPred.cap ", Tok::SetPred(*a), Tok::SetPred(*b)),
            RuleSetPred::Diff(a, b) => push_bin(stack, "(SetPred.diff ", Tok::SetPred(*a), Tok::SetPred(*b)),
            RuleSetPred::Subset(p) => push_un(stack, "(SetPred.subset ", Tok::SetPred(*p)),
            RuleSetPred::Seq(p) => push_un(stack, "(SetPred.seq ", Tok::SetPred(*p)),
            RuleSetPred::Times(ps) => {
                stack.push(Tok::Str("])"));
                for (i, &p) in ps.iter().enumerate().rev() {
                    stack.push(Tok::SetPred(p));
                    if i > 0 {
                        stack.push(Tok::Str(", "));
                    }
                }
                stack.push(Tok::Str("(SetPred.times ["));
            }
            RuleSetPred::FnSet(d, r) => push_bin(stack, "(SetPred.fnSet ", Tok::SetPred(*d), Tok::SetPred(*r)),
            RuleSetPred::RecSet(fs) => {
                stack.push(Tok::Str("])"));
                for (i, &(fid, sp)) in fs.iter().enumerate().rev() {
                    stack.push(Tok::Str(")"));
                    stack.push(Tok::SetPred(sp));
                    stack.push(Tok::Str(", "));
                    stack.push(Tok::Nat(fid));
                    stack.push(Tok::Str("("));
                    if i > 0 {
                        stack.push(Tok::Str(", "));
                    }
                }
                stack.push(Tok::Str("(SetPred.recSet ["));
            }
            RuleSetPred::Filter(d, p) => push_bin(stack, "(SetPred.filter ", Tok::SetPred(*d), Tok::Form(*p)),
        }
    }

    fn push_expr_tokens(&self, id: ExprId, group_count: usize, is_subgroup: bool, stack: &mut Vec<Tok>, out: &mut String) {
        match self.expr(id) {
            RuleExpr::Err => out.push_str("Expr.err"),
            RuleExpr::Atom(aid) => write!(out, "(Expr.atom {aid})").unwrap(),
            RuleExpr::Var(v) => {
                out.push_str("(Expr.var ");
                write_var(out, *v, is_subgroup);
                out.push(')');
            }
            RuleExpr::PrimeVar(v) => {
                out.push_str("(Expr.primeVar ");
                write_var(out, *v, is_subgroup);
                out.push(')');
            }
            RuleExpr::LocalVar(idx) => write!(out, "(Expr.localVar {idx})").unwrap(),
            RuleExpr::GroupSet(mask) => {
                out.push_str("(Expr.groupSet ");
                write_group_mask(out, group_count, *mask);
                out.push(')');
            }
            RuleExpr::SeqLit(es) => push_list_expr(stack, "(Expr.seqLit [", es),
            RuleExpr::SetEnum(es) => push_list_expr(stack, "(Expr.setEnum [", es),
            RuleExpr::RecLit(fs) => push_field_expr(stack, "(Expr.recLit [", fs),
            RuleExpr::ColonGt(k, v) => push_bin(stack, "(Expr.colonGt ", Tok::Expr(*k), Tok::Expr(*v)),
            RuleExpr::AtAt(f, g) => push_bin(stack, "(Expr.atAt ", Tok::Expr(*f), Tok::Expr(*g)),
            RuleExpr::FnApp(f, a) => push_bin(stack, "(Expr.fnApp ", Tok::Expr(*f), Tok::Expr(*a)),
            RuleExpr::Domain(f) => push_un(stack, "(Expr.domain ", Tok::Expr(*f)),
            RuleExpr::Except(b, k, r) => push_tri(stack, "(Expr.except ", Tok::Expr(*b), Tok::Expr(*k), Tok::Expr(*r)),
            RuleExpr::FnConstruct(d, b) => push_bin(stack, "(Expr.fnConstruct ", Tok::Expr(*d), Tok::Expr(*b)),
            RuleExpr::SetFilter(d, p) => push_bin(stack, "(Expr.setFilter ", Tok::Expr(*d), Tok::Form(*p)),
            RuleExpr::SetMap(d, b) => push_bin(stack, "(Expr.setMap ", Tok::Expr(*d), Tok::Expr(*b)),
            RuleExpr::Cup(a, b) => push_bin(stack, "(Expr.cup ", Tok::Expr(*a), Tok::Expr(*b)),
            RuleExpr::Cap(a, b) => push_bin(stack, "(Expr.cap ", Tok::Expr(*a), Tok::Expr(*b)),
            RuleExpr::SetMinus(a, b) => push_bin(stack, "(Expr.setMinus ", Tok::Expr(*a), Tok::Expr(*b)),
            RuleExpr::Union(s) => push_un(stack, "(Expr.union ", Tok::Expr(*s)),
            RuleExpr::Powerset(s) => push_un(stack, "(Expr.powerset ", Tok::Expr(*s)),
            RuleExpr::Cartesian(es) => push_list_expr(stack, "(Expr.cartesian [", es),
            RuleExpr::FnSet(d, r) => push_bin(stack, "(Expr.fnSet ", Tok::Expr(*d), Tok::Expr(*r)),
            RuleExpr::RecSet(fs) => push_field_expr(stack, "(Expr.recSet [", fs),
            RuleExpr::Card(s) => push_un(stack, "(Expr.card ", Tok::Expr(*s)),
            RuleExpr::Len(s) => push_un(stack, "(Expr.len ", Tok::Expr(*s)),
            RuleExpr::Head(s) => push_un(stack, "(Expr.head ", Tok::Expr(*s)),
            RuleExpr::Tail(s) => push_un(stack, "(Expr.tail ", Tok::Expr(*s)),
            RuleExpr::Append(s, e) => push_bin(stack, "(Expr.append ", Tok::Expr(*s), Tok::Expr(*e)),
            RuleExpr::Concat(a, b) => push_bin(stack, "(Expr.concat ", Tok::Expr(*a), Tok::Expr(*b)),
            RuleExpr::Subseq(s, lo, hi) => push_tri(stack, "(Expr.subseq ", Tok::Expr(*s), Tok::Expr(*lo), Tok::Expr(*hi)),
            RuleExpr::SelectSeq(s, p) => push_bin(stack, "(Expr.selectSeq ", Tok::Expr(*s), Tok::Form(*p)),
            _ => self.push_expr_tokens_ext(id, stack),
        }
    }

    fn push_expr_tokens_ext(&self, id: ExprId, stack: &mut Vec<Tok>) {
        match self.expr(id) {
            RuleExpr::FoldSeq { right, on_domain, seq, base, step } => {
                stack.push(Tok::Str(")"));
                stack.push(Tok::Expr(*step));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Expr(*base));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Expr(*seq));
                stack.push(Tok::Str(match (*right, *on_domain) {
                    (false, false) => "(Expr.foldSeq false false ",
                    (false, true) => "(Expr.foldSeq false true ",
                    (true, false) => "(Expr.foldSeq true false ",
                    (true, true) => "(Expr.foldSeq true true ",
                }));
            }
            RuleExpr::FoldSetAC { op, dom, base, elem } => {
                stack.push(Tok::Str(")"));
                stack.push(Tok::Expr(*elem));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Expr(*base));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Expr(*dom));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Str(op.lean_ctor()));
                stack.push(Tok::Str("(Expr.foldSetAC "));
            }
            RuleExpr::CopiesIn(e, b) => push_bin(stack, "(Expr.copiesIn ", Tok::Expr(*e), Tok::Expr(*b)),
            RuleExpr::BagCup(a, b) => push_bin(stack, "(Expr.bagCup ", Tok::Expr(*a), Tok::Expr(*b)),
            RuleExpr::BagDiff(a, b) => push_bin(stack, "(Expr.bagDiff ", Tok::Expr(*a), Tok::Expr(*b)),
            RuleExpr::BagUnion(s) => push_un(stack, "(Expr.bagUnion ", Tok::Expr(*s)),
            RuleExpr::BagCard(b) => push_un(stack, "(Expr.bagCard ", Tok::Expr(*b)),
            RuleExpr::BagOfAll(b, f) => push_bin(stack, "(Expr.bagOfAll ", Tok::Expr(*b), Tok::Expr(*f)),
            RuleExpr::FoldBag { op, bag, base } => {
                stack.push(Tok::Str(")"));
                stack.push(Tok::Expr(*base));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Expr(*bag));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Str(op.lean_ctor()));
                stack.push(Tok::Str("(Expr.foldBag "));
            }
            RuleExpr::Ite(c, y, n) => push_tri(stack, "(Expr.ite ", Tok::Form(*c), Tok::Expr(*y), Tok::Expr(*n)),
            RuleExpr::LetBind(v, b) => push_bin(stack, "(Expr.letBind ", Tok::Expr(*v), Tok::Expr(*b)),
            RuleExpr::OfForm(f) => push_un(stack, "(Expr.ofForm ", Tok::Form(*f)),
            RuleExpr::AtomOp { id, args } => {
                stack.push(Tok::Str("])"));
                push_expr_list(stack, args);
                stack.push(Tok::Str(" ["));
                stack.push(Tok::Nat(*id));
                stack.push(Tok::Str("(Expr.atomOp "));
            }
            RuleExpr::AtomSetOp { id, args } => {
                stack.push(Tok::Str("])"));
                push_expr_list(stack, args);
                stack.push(Tok::Str(" ["));
                stack.push(Tok::Nat(*id));
                stack.push(Tok::Str("(Expr.atomSetOp "));
            }
            RuleExpr::AtomSetAgg { id, set } => {
                stack.push(Tok::Str(")"));
                stack.push(Tok::Expr(*set));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Nat(*id));
                stack.push(Tok::Str("(Expr.atomSetAgg "));
            }
            RuleExpr::AtomChoose(d, p) => push_bin(stack, "(Expr.atomChoose ", Tok::Expr(*d), Tok::Form(*p)),
            RuleExpr::ChooseKeyFree(d, p) => push_bin(stack, "(Expr.chooseKeyFree ", Tok::Expr(*d), Tok::Form(*p)),
            RuleExpr::FixSet { bound, init, step } => {
                stack.push(Tok::Str(")"));
                stack.push(Tok::Expr(*step));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Expr(*init));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Nat(*bound as usize));
                stack.push(Tok::Str("(Expr.fixSet "));
            }
            RuleExpr::IterRec { fuel, init, cond, step, base } => {
                stack.push(Tok::Str(")"));
                stack.push(Tok::Expr(*base));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Expr(*step));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Form(*cond));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Expr(*init));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Nat(*fuel as usize));
                stack.push(Tok::Str("(Expr.iterRec "));
            }
            RuleExpr::LetRec { fuel, init, body } => {
                stack.push(Tok::Str(")"));
                stack.push(Tok::Expr(*body));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Expr(*init));
                stack.push(Tok::Str(" "));
                stack.push(Tok::Nat(*fuel as usize));
                stack.push(Tok::Str("(Expr.letRec "));
            }
            RuleExpr::RecCall(arg) => push_un(stack, "(Expr.recCall ", Tok::Expr(*arg)),
            _ => unreachable!("handled in push_expr_tokens"),
        }
    }
}

fn push_un(stack: &mut Vec<Tok>, prefix: &'static str, a: Tok) {
    stack.push(Tok::Str(")"));
    stack.push(a);
    stack.push(Tok::Str(prefix));
}

fn push_bin(stack: &mut Vec<Tok>, prefix: &'static str, a: Tok, b: Tok) {
    stack.push(Tok::Str(")"));
    stack.push(b);
    stack.push(Tok::Str(" "));
    stack.push(a);
    stack.push(Tok::Str(prefix));
}

fn push_tri(stack: &mut Vec<Tok>, prefix: &'static str, a: Tok, b: Tok, c: Tok) {
    stack.push(Tok::Str(")"));
    stack.push(c);
    stack.push(Tok::Str(" "));
    stack.push(b);
    stack.push(Tok::Str(" "));
    stack.push(a);
    stack.push(Tok::Str(prefix));
}

fn push_expr_list(stack: &mut Vec<Tok>, es: &[ExprId]) {
    for (i, &e) in es.iter().enumerate().rev() {
        stack.push(Tok::Expr(e));
        if i > 0 {
            stack.push(Tok::Str(", "));
        }
    }
}

fn push_list_expr(stack: &mut Vec<Tok>, prefix: &'static str, es: &[ExprId]) {
    stack.push(Tok::Str("])"));
    push_expr_list(stack, es);
    stack.push(Tok::Str(prefix));
}

fn push_field_expr(stack: &mut Vec<Tok>, prefix: &'static str, fs: &[(usize, ExprId)]) {
    stack.push(Tok::Str("])"));
    for (i, &(fid, e)) in fs.iter().enumerate().rev() {
        stack.push(Tok::Str(")"));
        stack.push(Tok::Expr(e));
        stack.push(Tok::Str(", "));
        stack.push(Tok::Nat(fid));
        stack.push(Tok::Str("("));
        if i > 0 {
            stack.push(Tok::Str(", "));
        }
    }
    stack.push(Tok::Str(prefix));
}

fn write_var(out: &mut String, v: RuleVar, is_subgroup: bool) {
    match v {
        RuleVar::State(idx) if is_subgroup => write!(out, "(.inl ⟨{idx}, by decide⟩)").unwrap(),
        RuleVar::State(idx) => write!(out, "⟨{idx}, by decide⟩").unwrap(),
        RuleVar::Const(cid) => write!(out, "(.inr ⟨{cid}, by decide⟩)").unwrap(),
    }
}

pub(in crate::optimize::phase) fn write_group_mask(out: &mut String, group_count: usize, mask: GroupMask) {
    let mut first = true;
    for gi in 0..group_count {
        if (mask & (1 << gi)) != 0 {
            if first {
                out.push_str("(fun g => ");
                first = false;
            } else {
                out.push_str(" || ");
            }
            write!(out, "g.val == {gi}").unwrap();
        }
    }
    if first {
        out.push_str("(fun _ => false)");
    } else {
        out.push(')');
    }
}
