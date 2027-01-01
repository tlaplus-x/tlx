//! Iterative, stack-safe sort evaluator mirroring `EquivSymCertificate.lean`
//! (`checkExprSortRec`, `checkFormSortRec`, `checkSetPredSortRec`) directly
//! over the shared [`RuleIr`] arena (`CODE-08`, `ARCH-07`).

use super::super::ir::{ExprId, FormId, RuleExpr, RuleForm, RuleIr, RuleSetPred, RuleVar, SetPredId};
use super::{
    group_mask_sort, sort_compatible, sort_except, sort_fn_app, sort_fn_dom_ran, sort_join, sort_non_int_key, sort_seq_elem, sort_set_elem,
    SortTy,
};
use crate::optimize::phase::equiv_sym::AtomKey;
use crate::optimize::phase::sym_norm::AcOpKind;

const MAX_SORT_DEPTH: usize = 128;
const MAX_EVAL_STEPS: usize = 2_000_000;

pub(super) struct SortCheckCtx<'a> {
    pub(super) ir: &'a RuleIr,
    pub(super) group_is_int: &'a [bool],
    pub(super) atoms: &'a [AtomKey],
    pub(super) var_sorts: &'a [SortTy],
    pub(super) const_sorts: &'a [SortTy],
}

#[derive(Clone, Copy)]
enum Step {
    Form(FormId),
    Expr(ExprId),
    SetPred(SetPredId),
    PopEnv(usize),
    PopRec,
    FinishExpr(ExprCont),
    FinishForm(FormCont),
    FinishSetPred(SpCont),
}

#[derive(Clone, Copy)]
enum ExprCont {
    SeqLit(usize),
    SetEnum(usize),
    RecLit(ExprId),
    ColonGt,
    AtAt,
    FnApp,
    Domain,
    ExceptRhs(ExprId),
    ExceptFinish,
    FnConstructBody(ExprId),
    FnConstructFinish,
    SetFilterPred(FormId),
    SetMapBody(ExprId),
    SetMapFinish,
    CupOrCap,
    SetMinus,
    Union,
    Powerset,
    Cartesian(usize),
    FnSet,
    RecSet(ExprId),
    Card,
    Len,
    Head,
    Tail,
    Append,
    Concat,
    Subseq,
    SelectSeqPred(FormId),
    FoldSeq1 { on_domain: bool, step: ExprId },
    FoldSeq2(ExprId),
    JoinNonTop,
    FoldSetACBody { op: AcOpKind, elem: ExprId },
    FoldSetACFinish(AcOpKind),
    CopiesIn,
    BagCup,
    BagDiff,
    BagUnion,
    BagCard,
    BagOfAllBody(ExprId),
    BagOfAllFinish,
    FoldBag(AcOpKind),
    LetBindBody(ExprId),
    AtomOp(usize),
    AtomSetOp(usize),
    AtomSetAgg,
    ChoosePred(FormId),
    FixSet1(ExprId),
    FixSet2(ExprId),
    IterRec1 { cond: FormId, step: ExprId, base: ExprId },
    IterRec2 { cond: FormId, step: ExprId, base: ExprId },
    IterRec3,
    LetRec1(ExprId),
    LetRec2(ExprId),
    RecCall,
    PushAtom,
}

#[derive(Clone, Copy)]
enum FormCont {
    OfExpr,
    CompatiblePair,
    SubsetEq,
    DropExpr,
    IsABag,
    BagIn,
    SqSubseteq,
    LetBindBody(FormId),
    QuantBody(FormId),
    AtomRel(usize),
}

#[derive(Clone, Copy)]
enum SpCont {
    Expr,
    Enum(usize),
    CupOrCap,
    Diff,
    Subset,
    Seq,
    Times(usize),
    FnSet,
    RecSet(SetPredId),
    FilterPred(FormId),
}

struct EvalState {
    work: Vec<Step>,
    vals: Vec<SortTy>,
    env: Vec<SortTy>,
    rec_stack: Vec<Option<(SortTy, SortTy)>>,
}

impl EvalState {
    fn with_step(root: Step, env_head_first: &[SortTy]) -> Self {
        // Lean's `checkFormSort` stores locals head-first (`env[0]` is De Bruijn 0),
        // whereas `EvalState.env` is a stack whose top (`last`) is De Bruijn 0.
        let env = env_head_first.iter().rev().cloned().collect();
        Self { work: vec![root], vals: Vec::new(), env, rec_stack: vec![None] }
    }

    fn push_val(&mut self, ty: SortTy) -> Option<()> {
        (ty.depth() <= MAX_SORT_DEPTH).then(|| self.vals.push(ty))
    }

    fn pop_val(&mut self) -> Option<SortTy> {
        self.vals.pop()
    }

    fn drain_vals(&mut self, count: usize) -> Option<Vec<SortTy>> {
        let start = self.vals.len().checked_sub(count)?;
        Some(self.vals.drain(start..).collect())
    }

    fn lookup_local(&self, idx: usize) -> Option<SortTy> {
        self.env.len().checked_sub(1 + idx).map(|i| self.env[i].clone())
    }

    fn current_rec(&self) -> Option<&(SortTy, SortTy)> {
        self.rec_stack.last().and_then(Option::as_ref)
    }

    fn push_exprs_rev(&mut self, es: &[ExprId]) {
        for &e in es.iter().rev() {
            self.work.push(Step::Expr(e));
        }
    }
}

impl<'a> SortCheckCtx<'a> {
    pub(super) fn check_form_id(&self, root: FormId) -> bool {
        self.check_form_id_with_env(root, &[])
    }

    pub(super) fn check_form_id_with_env(&self, root: FormId, env_head_first: &[SortTy]) -> bool {
        self.run_step_with_env(Step::Form(root), env_head_first).is_some_and(|vals| vals.is_empty())
    }

    pub(super) fn eval_expr_id_with_env(&self, root: ExprId, env_head_first: &[SortTy]) -> Option<SortTy> {
        let vals = self.run_step_with_env(Step::Expr(root), env_head_first)?;
        match vals.as_slice() {
            [ty] if !ty.is_top() => Some(ty.clone()),
            _ => None,
        }
    }

    pub(super) fn eval_set_pred_id_with_env(&self, root: SetPredId, env_head_first: &[SortTy]) -> Option<SortTy> {
        let vals = self.run_step_with_env(Step::SetPred(root), env_head_first)?;
        match vals.as_slice() {
            [ty] if !ty.is_top() => Some(ty.clone()),
            _ => None,
        }
    }

    pub(super) fn check_expr_id_with_env(&self, root: ExprId, env_head_first: &[SortTy]) -> bool {
        self.eval_expr_id_with_env(root, env_head_first).is_some()
    }

    pub(super) fn check_set_pred_id_with_env(&self, root: SetPredId, env_head_first: &[SortTy]) -> bool {
        self.eval_set_pred_id_with_env(root, env_head_first).is_some()
    }

    fn atom_pos(&self, id: usize) -> Option<usize> {
        match self.atoms.get(id) {
            Some(AtomKey::Int(n)) => usize::try_from(*n).ok().filter(|&pos| pos >= 1),
            _ => None,
        }
    }

    fn var_sort(&self, v: RuleVar) -> Option<SortTy> {
        match v {
            RuleVar::State(i) => Some(self.var_sorts.get(i).cloned().unwrap_or(SortTy::AnyKeyFree)),
            RuleVar::Const(i) => self.const_sorts.get(i).cloned(),
        }
    }

    fn run_step_with_env(&self, root: Step, env_head_first: &[SortTy]) -> Option<Vec<SortTy>> {
        let initial_env_len = env_head_first.len();
        let mut st = EvalState::with_step(root, env_head_first);
        let mut steps = 0usize;
        while let Some(step) = st.work.pop() {
            steps += 1;
            if steps > MAX_EVAL_STEPS {
                return None;
            }
            match step {
                Step::Form(id) => self.expand_form(id, &mut st),
                Step::Expr(id) => self.expand_expr(id, &mut st)?,
                Step::SetPred(id) => self.expand_set_pred(id, &mut st)?,
                Step::PopEnv(n) => {
                    let new_len = st.env.len().checked_sub(n)?;
                    if new_len < initial_env_len {
                        return None;
                    }
                    st.env.truncate(new_len);
                }
                Step::PopRec => {
                    st.rec_stack.pop()?;
                }
                Step::FinishForm(cont) => self.finish_form(cont, &mut st)?,
                Step::FinishSetPred(cont) => self.finish_set_pred(cont, &mut st)?,
                Step::FinishExpr(cont) => self.finish_expr(cont, &mut st)?,
            }
        }
        (st.env.len() == initial_env_len).then_some(st.vals)
    }

    fn expand_form(&self, id: FormId, st: &mut EvalState) {
        match self.ir.form(id) {
            RuleForm::Truth(_) => {}
            RuleForm::OfExpr(e) => {
                st.work.push(Step::FinishForm(FormCont::OfExpr));
                st.work.push(Step::Expr(*e));
            }
            RuleForm::Eq(a, b) => {
                st.work.push(Step::FinishForm(FormCont::CompatiblePair));
                st.work.push(Step::Expr(*b));
                st.work.push(Step::Expr(*a));
            }
            RuleForm::Mem(elem, set) => {
                st.work.push(Step::FinishForm(FormCont::CompatiblePair));
                st.work.push(Step::SetPred(*set));
                st.work.push(Step::Expr(*elem));
            }
            RuleForm::SubsetEq(sub, sup) => {
                st.work.push(Step::FinishForm(FormCont::SubsetEq));
                st.work.push(Step::SetPred(*sup));
                st.work.push(Step::Expr(*sub));
            }
            RuleForm::IsFiniteSet(e) => {
                st.work.push(Step::FinishForm(FormCont::DropExpr));
                st.work.push(Step::Expr(*e));
            }
            RuleForm::IsABag(b) => {
                st.work.push(Step::FinishForm(FormCont::IsABag));
                st.work.push(Step::Expr(*b));
            }
            RuleForm::BagIn(elem, bag) => {
                st.work.push(Step::FinishForm(FormCont::BagIn));
                st.work.push(Step::Expr(*bag));
                st.work.push(Step::Expr(*elem));
            }
            RuleForm::SqSubseteq(b1, b2) => {
                st.work.push(Step::FinishForm(FormCont::SqSubseteq));
                st.work.push(Step::Expr(*b2));
                st.work.push(Step::Expr(*b1));
            }
            RuleForm::Conj(a, b) | RuleForm::Disj(a, b) | RuleForm::Impl(a, b) | RuleForm::Iff(a, b) => {
                st.work.push(Step::Form(*b));
                st.work.push(Step::Form(*a));
            }
            RuleForm::Neg(a) => st.work.push(Step::Form(*a)),
            RuleForm::Ite(c, y, n) => {
                st.work.push(Step::Form(*n));
                st.work.push(Step::Form(*y));
                st.work.push(Step::Form(*c));
            }
            RuleForm::LetBind(val, body) => {
                st.work.push(Step::FinishForm(FormCont::LetBindBody(*body)));
                st.work.push(Step::Expr(*val));
            }
            RuleForm::All(dom, body) | RuleForm::Some(dom, body) => {
                st.work.push(Step::FinishForm(FormCont::QuantBody(*body)));
                st.work.push(Step::SetPred(*dom));
            }
            RuleForm::AtomRel { args, .. } => {
                st.work.push(Step::FinishForm(FormCont::AtomRel(args.len())));
                st.push_exprs_rev(args);
            }
        }
    }

    fn finish_form(&self, cont: FormCont, st: &mut EvalState) -> Option<()> {
        let g = self.group_is_int;
        match cont {
            FormCont::OfExpr => sort_non_int_key(g, &st.pop_val()?).then_some(()),
            FormCont::CompatiblePair => {
                let tb = st.pop_val()?;
                let ta = st.pop_val()?;
                sort_compatible(g, &ta, &tb).then_some(())
            }
            FormCont::SubsetEq => {
                let tsup = st.pop_val()?;
                let ts = st.pop_val()?;
                let te = sort_set_elem(&ts)?;
                sort_compatible(g, &te, &tsup).then_some(())
            }
            FormCont::DropExpr => {
                let _ = st.pop_val()?;
                Some(())
            }
            FormCont::IsABag => {
                let bt = st.pop_val()?;
                (sort_non_int_key(g, &bt) || sort_fn_dom_ran(g, &bt).is_some_and(|(_, rn)| sort_non_int_key(g, &rn))).then_some(())
            }
            FormCont::BagIn => {
                let tb = st.pop_val()?;
                let te = st.pop_val()?;
                let (dm, rn) = sort_fn_dom_ran(g, &tb)?;
                (sort_compatible(g, &dm, &te) && sort_non_int_key(g, &rn)).then_some(())
            }
            FormCont::SqSubseteq => {
                let t2 = st.pop_val()?;
                let t1 = st.pop_val()?;
                let (d1, r1) = sort_fn_dom_ran(g, &t1)?;
                let (d2, r2) = sort_fn_dom_ran(g, &t2)?;
                (sort_compatible(g, &d1, &d2) && sort_non_int_key(g, &r1) && sort_non_int_key(g, &r2)).then_some(())
            }
            FormCont::LetBindBody(body) | FormCont::QuantBody(body) => {
                let ty = st.pop_val()?;
                st.env.push(ty);
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Form(body));
                Some(())
            }
            FormCont::AtomRel(n) => {
                let ts = st.drain_vals(n)?;
                ts.iter().all(|t| sort_non_int_key(g, t)).then_some(())
            }
        }
    }

    fn expand_set_pred(&self, id: SetPredId, st: &mut EvalState) -> Option<()> {
        match self.ir.set_pred(id) {
            RuleSetPred::Expr(e) => {
                st.work.push(Step::FinishSetPred(SpCont::Expr));
                st.work.push(Step::Expr(*e));
            }
            RuleSetPred::AtomPred(_) => st.push_val(SortTy::Atom)?,
            RuleSetPred::Group(mask) => {
                let k = group_mask_sort(self.group_is_int, *mask);
                if k.is_top() {
                    return None;
                }
                st.push_val(k)?;
            }
            RuleSetPred::Enum(es) => {
                st.work.push(Step::FinishSetPred(SpCont::Enum(es.len())));
                st.push_exprs_rev(es);
            }
            RuleSetPred::Cup(a, b) | RuleSetPred::Cap(a, b) => {
                st.work.push(Step::FinishSetPred(SpCont::CupOrCap));
                st.work.push(Step::SetPred(*b));
                st.work.push(Step::SetPred(*a));
            }
            RuleSetPred::Diff(a, b) => {
                st.work.push(Step::FinishSetPred(SpCont::Diff));
                st.work.push(Step::SetPred(*b));
                st.work.push(Step::SetPred(*a));
            }
            RuleSetPred::Subset(p) => {
                st.work.push(Step::FinishSetPred(SpCont::Subset));
                st.work.push(Step::SetPred(*p));
            }
            RuleSetPred::Seq(p) => {
                st.work.push(Step::FinishSetPred(SpCont::Seq));
                st.work.push(Step::SetPred(*p));
            }
            RuleSetPred::Times(ps) => {
                st.work.push(Step::FinishSetPred(SpCont::Times(ps.len())));
                for &p in ps.iter().rev() {
                    st.work.push(Step::SetPred(p));
                }
            }
            RuleSetPred::FnSet(dom, ran) => {
                st.work.push(Step::FinishSetPred(SpCont::FnSet));
                st.work.push(Step::SetPred(*ran));
                st.work.push(Step::SetPred(*dom));
            }
            RuleSetPred::RecSet(fields) => {
                st.work.push(Step::FinishSetPred(SpCont::RecSet(id)));
                for &(_, p) in fields.iter().rev() {
                    st.work.push(Step::SetPred(p));
                }
            }
            RuleSetPred::Filter(dom, pred) => {
                st.work.push(Step::FinishSetPred(SpCont::FilterPred(*pred)));
                st.work.push(Step::SetPred(*dom));
            }
        }
        Some(())
    }

    fn finish_set_pred(&self, cont: SpCont, st: &mut EvalState) -> Option<()> {
        let g = self.group_is_int;
        match cont {
            SpCont::Expr => {
                let s = sort_set_elem(&st.pop_val()?)?;
                st.push_val(s)
            }
            SpCont::Enum(n) => {
                let ts = st.drain_vals(n)?;
                let e = ts.iter().fold(SortTy::Bot, |acc, t| sort_join(g, &acc, t));
                if e.is_top() {
                    return None;
                }
                st.push_val(e)
            }
            SpCont::CupOrCap => {
                let eb = st.pop_val()?;
                let ea = st.pop_val()?;
                if !sort_compatible(g, &ea, &eb) {
                    return None;
                }
                let j = sort_join(g, &ea, &eb);
                if j.is_top() {
                    return None;
                }
                st.push_val(j)
            }
            SpCont::Diff => {
                let eb = st.pop_val()?;
                let ea = st.pop_val()?;
                if !sort_compatible(g, &ea, &eb) {
                    return None;
                }
                st.push_val(ea)
            }
            SpCont::Subset => {
                let e = st.pop_val()?;
                st.push_val(SortTy::Set(Box::new(e)))
            }
            SpCont::Seq => {
                let e = st.pop_val()?;
                st.push_val(SortTy::Seq(Box::new(e)))
            }
            SpCont::Times(n) => {
                let ts = st.drain_vals(n)?;
                st.push_val(SortTy::Tup(ts))
            }
            SpCont::FnSet => {
                let re = st.pop_val()?;
                let de = st.pop_val()?;
                st.push_val(SortTy::Fn(Box::new(de), Box::new(re)))
            }
            SpCont::RecSet(id) => {
                let RuleSetPred::RecSet(fields) = self.ir.set_pred(id) else { return None };
                let ts = st.drain_vals(fields.len())?;
                let fs: Vec<(usize, SortTy)> = fields.iter().map(|(k, _)| *k).zip(ts).collect();
                st.push_val(SortTy::Record(fs))
            }
            SpCont::FilterPred(pred) => {
                let elem = st.pop_val()?;
                st.push_val(elem.clone())?;
                st.env.push(elem);
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Form(pred));
                Some(())
            }
        }
    }

    fn expand_expr(&self, id: ExprId, st: &mut EvalState) -> Option<()> {
        match self.ir.expr(id) {
            RuleExpr::Err => return None,
            RuleExpr::Atom(aid) => st.push_val(SortTy::AtomLit(*aid))?,
            RuleExpr::Var(v) | RuleExpr::PrimeVar(v) => st.push_val(self.var_sort(*v)?)?,
            RuleExpr::LocalVar(idx) => st.push_val(st.lookup_local(*idx)?)?,
            RuleExpr::GroupSet(mask) => {
                let k = group_mask_sort(self.group_is_int, *mask);
                if k.is_top() {
                    return None;
                }
                st.push_val(SortTy::Set(Box::new(k)))?;
            }
            RuleExpr::SeqLit(es) => {
                st.work.push(Step::FinishExpr(ExprCont::SeqLit(es.len())));
                st.push_exprs_rev(es);
            }
            RuleExpr::SetEnum(es) => {
                st.work.push(Step::FinishExpr(ExprCont::SetEnum(es.len())));
                st.push_exprs_rev(es);
            }
            RuleExpr::RecLit(fs) => {
                st.work.push(Step::FinishExpr(ExprCont::RecLit(id)));
                for &(_, e) in fs.iter().rev() {
                    st.work.push(Step::Expr(e));
                }
            }
            RuleExpr::ColonGt(k, v) => push_bin(st, ExprCont::ColonGt, *k, *v),
            RuleExpr::AtAt(f, h) => push_bin(st, ExprCont::AtAt, *f, *h),
            RuleExpr::FnApp(f, arg) => push_bin(st, ExprCont::FnApp, *f, *arg),
            RuleExpr::Domain(f) => push_un(st, ExprCont::Domain, *f),
            RuleExpr::Except(base, key, rhs) => {
                st.work.push(Step::FinishExpr(ExprCont::ExceptRhs(*rhs)));
                st.work.push(Step::Expr(*key));
                st.work.push(Step::Expr(*base));
            }
            RuleExpr::FnConstruct(dom, body) => push_un(st, ExprCont::FnConstructBody(*body), *dom),
            RuleExpr::SetFilter(dom, pred) => push_un(st, ExprCont::SetFilterPred(*pred), *dom),
            RuleExpr::SetMap(dom, body) => push_un(st, ExprCont::SetMapBody(*body), *dom),
            RuleExpr::Cup(a, b) | RuleExpr::Cap(a, b) => push_bin(st, ExprCont::CupOrCap, *a, *b),
            RuleExpr::SetMinus(a, b) => push_bin(st, ExprCont::SetMinus, *a, *b),
            RuleExpr::Union(s) => push_un(st, ExprCont::Union, *s),
            RuleExpr::Powerset(s) => push_un(st, ExprCont::Powerset, *s),
            RuleExpr::Cartesian(sets) => {
                st.work.push(Step::FinishExpr(ExprCont::Cartesian(sets.len())));
                st.push_exprs_rev(sets);
            }
            RuleExpr::FnSet(dom, ran) => push_bin(st, ExprCont::FnSet, *dom, *ran),
            RuleExpr::RecSet(fields) => {
                st.work.push(Step::FinishExpr(ExprCont::RecSet(id)));
                for &(_, e) in fields.iter().rev() {
                    st.work.push(Step::Expr(e));
                }
            }
            RuleExpr::Card(s) => push_un(st, ExprCont::Card, *s),
            RuleExpr::Len(s) => push_un(st, ExprCont::Len, *s),
            RuleExpr::Head(s) => push_un(st, ExprCont::Head, *s),
            RuleExpr::Tail(s) => push_un(st, ExprCont::Tail, *s),
            RuleExpr::Append(s, elem) => push_bin(st, ExprCont::Append, *s, *elem),
            RuleExpr::Concat(a, b) => push_bin(st, ExprCont::Concat, *a, *b),
            _ => self.expand_expr_ext(id, st),
        }
        Some(())
    }

    fn expand_expr_ext(&self, id: ExprId, st: &mut EvalState) {
        match self.ir.expr(id) {
            RuleExpr::Subseq(s, lo, hi) => {
                st.work.push(Step::FinishExpr(ExprCont::Subseq));
                st.work.push(Step::Expr(*hi));
                st.work.push(Step::Expr(*lo));
                st.work.push(Step::Expr(*s));
            }
            RuleExpr::SelectSeq(s, pred) => push_un(st, ExprCont::SelectSeqPred(*pred), *s),
            RuleExpr::FoldSeq { on_domain, seq, base, step, .. } => {
                st.work.push(Step::FinishExpr(ExprCont::FoldSeq1 { on_domain: *on_domain, step: *step }));
                st.work.push(Step::Expr(*base));
                st.work.push(Step::Expr(*seq));
            }
            RuleExpr::FoldSetAC { op, dom, base, elem } => {
                st.work.push(Step::FinishExpr(ExprCont::FoldSetACBody { op: *op, elem: *elem }));
                st.work.push(Step::Expr(*base));
                st.work.push(Step::Expr(*dom));
            }
            RuleExpr::CopiesIn(elem, bag) => push_bin(st, ExprCont::CopiesIn, *elem, *bag),
            RuleExpr::BagCup(b1, b2) => push_bin(st, ExprCont::BagCup, *b1, *b2),
            RuleExpr::BagDiff(b1, b2) => push_bin(st, ExprCont::BagDiff, *b1, *b2),
            RuleExpr::BagUnion(s) => push_un(st, ExprCont::BagUnion, *s),
            RuleExpr::BagCard(b) => push_un(st, ExprCont::BagCard, *b),
            RuleExpr::BagOfAll(bag, f) => push_un(st, ExprCont::BagOfAllBody(*f), *bag),
            RuleExpr::FoldBag { op, bag, base } => push_bin(st, ExprCont::FoldBag(*op), *bag, *base),
            RuleExpr::Ite(cond, yes, no) => {
                st.work.push(Step::FinishExpr(ExprCont::JoinNonTop));
                st.work.push(Step::Expr(*no));
                st.work.push(Step::Expr(*yes));
                st.work.push(Step::Form(*cond));
            }
            RuleExpr::LetBind(val, body) => push_un(st, ExprCont::LetBindBody(*body), *val),
            RuleExpr::OfForm(f) => {
                st.work.push(Step::FinishExpr(ExprCont::PushAtom));
                st.work.push(Step::Form(*f));
            }
            RuleExpr::AtomOp { args, .. } => {
                st.work.push(Step::FinishExpr(ExprCont::AtomOp(args.len())));
                st.push_exprs_rev(args);
            }
            RuleExpr::AtomSetOp { args, .. } => {
                st.work.push(Step::FinishExpr(ExprCont::AtomSetOp(args.len())));
                st.push_exprs_rev(args);
            }
            RuleExpr::AtomSetAgg { set, .. } => push_un(st, ExprCont::AtomSetAgg, *set),
            RuleExpr::AtomChoose(dom, pred) | RuleExpr::ChooseKeyFree(dom, pred) => push_un(st, ExprCont::ChoosePred(*pred), *dom),
            RuleExpr::FixSet { init, step, .. } => push_un(st, ExprCont::FixSet1(*step), *init),
            RuleExpr::IterRec { init, cond, step, base, .. } => {
                push_un(st, ExprCont::IterRec1 { cond: *cond, step: *step, base: *base }, *init);
            }
            RuleExpr::LetRec { init, body, .. } => push_un(st, ExprCont::LetRec1(*body), *init),
            RuleExpr::RecCall(arg) => push_un(st, ExprCont::RecCall, *arg),
            _ => unreachable!("handled in expand_expr"),
        }
    }

    fn finish_expr(&self, cont: ExprCont, st: &mut EvalState) -> Option<()> {
        let g = self.group_is_int;
        match cont {
            ExprCont::SeqLit(n) => {
                let ts = st.drain_vals(n)?;
                st.push_val(SortTy::Tup(ts))
            }
            ExprCont::SetEnum(n) => {
                let ts = st.drain_vals(n)?;
                let elem = ts.iter().fold(SortTy::Bot, |acc, t| sort_join(g, &acc, t));
                if elem.is_top() {
                    return None;
                }
                st.push_val(SortTy::Set(Box::new(elem)))
            }
            ExprCont::RecLit(id) => {
                let RuleExpr::RecLit(fields) = self.ir.expr(id) else { return None };
                let ts = st.drain_vals(fields.len())?;
                let fs: Vec<(usize, SortTy)> = fields.iter().map(|(k, _)| *k).zip(ts).collect();
                st.push_val(SortTy::Record(fs))
            }
            ExprCont::ColonGt => {
                let vt = st.pop_val()?;
                let kt = st.pop_val()?;
                if kt.is_top() || vt.is_top() {
                    return None;
                }
                st.push_val(SortTy::Fn(Box::new(kt), Box::new(vt)))
            }
            ExprCont::AtAt => {
                let gt = st.pop_val()?;
                let ft = st.pop_val()?;
                let (d1, r1) = sort_fn_dom_ran(g, &ft)?;
                let (d2, r2) = sort_fn_dom_ran(g, &gt)?;
                if !sort_compatible(g, &d1, &d2) {
                    return None;
                }
                let dm = sort_join(g, &d1, &d2);
                let rn = sort_join(g, &r1, &r2);
                if dm.is_top() || rn.is_top() {
                    return None;
                }
                st.push_val(SortTy::Fn(Box::new(dm), Box::new(rn)))
            }
            ExprCont::FnApp => {
                let argt = st.pop_val()?;
                let ft = st.pop_val()?;
                let r = sort_fn_app(g, &|id| self.atom_pos(id), &ft, &argt);
                if r.is_top() {
                    return None;
                }
                st.push_val(r)
            }
            ExprCont::Domain => {
                let ft = st.pop_val()?;
                let (dm, _) = sort_fn_dom_ran(g, &ft)?;
                if dm.is_top() {
                    return None;
                }
                st.push_val(SortTy::Set(Box::new(dm)))
            }
            ExprCont::ExceptRhs(rhs) => {
                let kt = st.pop_val()?;
                let bt = st.pop_val()?;
                let at_ty = sort_fn_app(g, &|id| self.atom_pos(id), &bt, &kt);
                if at_ty.is_top() {
                    return None;
                }
                st.push_val(bt)?;
                st.push_val(kt)?;
                st.env.push(at_ty);
                st.work.push(Step::FinishExpr(ExprCont::ExceptFinish));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Expr(rhs));
                Some(())
            }
            ExprCont::ExceptFinish => {
                let vt = st.pop_val()?;
                let kt = st.pop_val()?;
                let bt = st.pop_val()?;
                let res = sort_except(g, &|id| self.atom_pos(id), &bt, &kt, &vt);
                if res.is_top() {
                    return None;
                }
                st.push_val(res)
            }
            ExprCont::FnConstructBody(body) => {
                let elem = sort_set_elem(&st.pop_val()?)?;
                st.push_val(elem.clone())?;
                st.env.push(elem);
                st.work.push(Step::FinishExpr(ExprCont::FnConstructFinish));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Expr(body));
                Some(())
            }
            ExprCont::FnConstructFinish => {
                let bt = st.pop_val()?;
                let elem = st.pop_val()?;
                if bt.is_top() {
                    return None;
                }
                st.push_val(SortTy::Fn(Box::new(elem), Box::new(bt)))
            }
            ExprCont::SetFilterPred(pred) => {
                let elem = sort_set_elem(&st.pop_val()?)?;
                st.push_val(SortTy::Set(Box::new(elem.clone())))?;
                st.env.push(elem);
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Form(pred));
                Some(())
            }
            ExprCont::SetMapBody(body) => {
                let elem = sort_set_elem(&st.pop_val()?)?;
                st.env.push(elem);
                st.work.push(Step::FinishExpr(ExprCont::SetMapFinish));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Expr(body));
                Some(())
            }
            ExprCont::SetMapFinish => {
                let bt = st.pop_val()?;
                if bt.is_top() {
                    return None;
                }
                st.push_val(SortTy::Set(Box::new(bt)))
            }
            _ => self.finish_expr_collections(cont, st),
        }
    }

    fn finish_expr_collections(&self, cont: ExprCont, st: &mut EvalState) -> Option<()> {
        let g = self.group_is_int;
        match cont {
            ExprCont::CupOrCap => {
                let eb = sort_set_elem(&st.pop_val()?)?;
                let ea = sort_set_elem(&st.pop_val()?)?;
                if !sort_compatible(g, &ea, &eb) {
                    return None;
                }
                let j = sort_join(g, &ea, &eb);
                if j.is_top() {
                    return None;
                }
                st.push_val(SortTy::Set(Box::new(j)))
            }
            ExprCont::SetMinus => {
                let eb = sort_set_elem(&st.pop_val()?)?;
                let ea = sort_set_elem(&st.pop_val()?)?;
                if !sort_compatible(g, &ea, &eb) {
                    return None;
                }
                st.push_val(SortTy::Set(Box::new(ea)))
            }
            ExprCont::Union => {
                let inner = sort_set_elem(&st.pop_val()?)?;
                let e = sort_set_elem(&inner)?;
                st.push_val(SortTy::Set(Box::new(e)))
            }
            ExprCont::Powerset => {
                let e = sort_set_elem(&st.pop_val()?)?;
                st.push_val(SortTy::Set(Box::new(SortTy::Set(Box::new(e)))))
            }
            ExprCont::Cartesian(n) => {
                let ts = st.drain_vals(n)?;
                let elems = ts.iter().map(sort_set_elem).collect::<Option<Vec<_>>>()?;
                st.push_val(SortTy::Set(Box::new(SortTy::Tup(elems))))
            }
            ExprCont::FnSet => {
                let re = sort_set_elem(&st.pop_val()?)?;
                let de = sort_set_elem(&st.pop_val()?)?;
                st.push_val(SortTy::Set(Box::new(SortTy::Fn(Box::new(de), Box::new(re)))))
            }
            ExprCont::RecSet(id) => {
                let RuleExpr::RecSet(fields) = self.ir.expr(id) else { return None };
                let ts = st.drain_vals(fields.len())?;
                let efs = fields.iter().map(|(k, _)| *k).zip(ts).map(|(k, s)| Some((k, sort_set_elem(&s)?))).collect::<Option<Vec<_>>>()?;
                st.push_val(SortTy::Set(Box::new(SortTy::Record(efs))))
            }
            ExprCont::Card => {
                let _ = sort_set_elem(&st.pop_val()?)?;
                st.push_val(SortTy::Atom)
            }
            ExprCont::Len => match st.pop_val()? {
                SortTy::Tup(_) => st.push_val(SortTy::Atom),
                s => {
                    let _ = sort_seq_elem(g, &s)?;
                    st.push_val(SortTy::Atom)
                }
            },
            ExprCont::Head => match st.pop_val()? {
                SortTy::Tup(xs) if !xs.is_empty() => st.push_val(xs[0].clone()),
                s => {
                    let e = sort_seq_elem(g, &s)?;
                    st.push_val(e)
                }
            },
            ExprCont::Tail => match st.pop_val()? {
                SortTy::Tup(xs) if !xs.is_empty() => st.push_val(SortTy::Tup(xs[1..].to_vec())),
                s => {
                    let e = sort_seq_elem(g, &s)?;
                    st.push_val(SortTy::Seq(Box::new(e)))
                }
            },
            ExprCont::Append => {
                let et = st.pop_val()?;
                match st.pop_val()? {
                    SortTy::Tup(mut ts) => {
                        if et.is_top() {
                            return None;
                        }
                        ts.push(et);
                        st.push_val(SortTy::Tup(ts))
                    }
                    other => {
                        let se = sort_seq_elem(g, &other)?;
                        let j = sort_join(g, &se, &et);
                        if j.is_top() {
                            return None;
                        }
                        st.push_val(SortTy::Seq(Box::new(j)))
                    }
                }
            }
            ExprCont::Concat => {
                let sb = st.pop_val()?;
                let sa = st.pop_val()?;
                match (sa, sb) {
                    (SortTy::Tup(mut ta), SortTy::Tup(tb)) => {
                        ta.extend(tb);
                        st.push_val(SortTy::Tup(ta))
                    }
                    (sa, sb) => {
                        let ea = sort_seq_elem(g, &sa)?;
                        let eb = sort_seq_elem(g, &sb)?;
                        let j = sort_join(g, &ea, &eb);
                        if j.is_top() {
                            return None;
                        }
                        st.push_val(SortTy::Seq(Box::new(j)))
                    }
                }
            }
            ExprCont::Subseq => {
                let ht = st.pop_val()?;
                let lt = st.pop_val()?;
                let s = st.pop_val()?;
                if !sort_non_int_key(g, &lt) || !sort_non_int_key(g, &ht) {
                    return None;
                }
                let e = sort_seq_elem(g, &s)?;
                st.push_val(SortTy::Seq(Box::new(e)))
            }
            ExprCont::SelectSeqPred(pred) => {
                let e = sort_seq_elem(g, &st.pop_val()?)?;
                st.push_val(SortTy::Seq(Box::new(e.clone())))?;
                st.env.push(e);
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Form(pred));
                Some(())
            }
            _ => self.finish_expr_folds_bags_rec(cont, st),
        }
    }

    fn finish_expr_folds_bags_rec(&self, cont: ExprCont, st: &mut EvalState) -> Option<()> {
        let g = self.group_is_int;
        match cont {
            ExprCont::FoldSeq1 { on_domain, step } => {
                let bt = st.pop_val()?;
                let se = sort_seq_elem(g, &st.pop_val()?)?;
                let item_ty = if on_domain { SortTy::Atom } else { se };
                st.push_val(item_ty.clone())?;
                st.push_val(bt.clone())?;
                st.env.push(bt);
                st.env.push(item_ty);
                st.work.push(Step::FinishExpr(ExprCont::FoldSeq2(step)));
                st.work.push(Step::PopEnv(2));
                st.work.push(Step::Expr(step));
                Some(())
            }
            ExprCont::FoldSeq2(step) => {
                let r1 = st.pop_val()?;
                let bt = st.pop_val()?;
                let item_ty = st.pop_val()?;
                let acc = sort_join(g, &bt, &r1);
                if acc.is_top() {
                    return None;
                }
                st.push_val(acc.clone())?;
                st.env.push(acc);
                st.env.push(item_ty);
                st.work.push(Step::FinishExpr(ExprCont::JoinNonTop));
                st.work.push(Step::PopEnv(2));
                st.work.push(Step::Expr(step));
                Some(())
            }
            ExprCont::JoinNonTop => {
                let b = st.pop_val()?;
                let a = st.pop_val()?;
                let j = sort_join(g, &a, &b);
                if j.is_top() {
                    return None;
                }
                st.push_val(j)
            }
            ExprCont::FoldSetACBody { op, elem } => {
                let bt = st.pop_val()?;
                let de = sort_set_elem(&st.pop_val()?)?;
                st.push_val(bt)?;
                st.env.push(de);
                st.work.push(Step::FinishExpr(ExprCont::FoldSetACFinish(op)));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Expr(elem));
                Some(())
            }
            ExprCont::FoldSetACFinish(op) => {
                let et = st.pop_val()?;
                let bt = st.pop_val()?;
                let out = self.check_ac_combine(op, &bt, &et)?;
                st.push_val(out)
            }
            ExprCont::CopiesIn => {
                let (dm, rn) = sort_fn_dom_ran(g, &st.pop_val()?)?;
                let et = st.pop_val()?;
                if !sort_compatible(g, &dm, &et) || !sort_non_int_key(g, &rn) {
                    return None;
                }
                st.push_val(SortTy::Atom)
            }
            ExprCont::BagCup => {
                let (d2, r2) = sort_fn_dom_ran(g, &st.pop_val()?)?;
                let (d1, r1) = sort_fn_dom_ran(g, &st.pop_val()?)?;
                if !sort_compatible(g, &d1, &d2) || !sort_non_int_key(g, &r1) || !sort_non_int_key(g, &r2) {
                    return None;
                }
                let dm = sort_join(g, &d1, &d2);
                if dm.is_top() {
                    return None;
                }
                st.push_val(SortTy::Fn(Box::new(dm), Box::new(SortTy::Atom)))
            }
            ExprCont::BagDiff => {
                let (d2, r2) = sort_fn_dom_ran(g, &st.pop_val()?)?;
                let (d1, r1) = sort_fn_dom_ran(g, &st.pop_val()?)?;
                if !sort_compatible(g, &d1, &d2) || !sort_non_int_key(g, &r1) || !sort_non_int_key(g, &r2) {
                    return None;
                }
                st.push_val(SortTy::Fn(Box::new(d1), Box::new(SortTy::Atom)))
            }
            ExprCont::BagUnion => {
                let bt = sort_set_elem(&st.pop_val()?)?;
                let (dm, rn) = sort_fn_dom_ran(g, &bt)?;
                if !sort_non_int_key(g, &rn) {
                    return None;
                }
                st.push_val(SortTy::Fn(Box::new(dm), Box::new(SortTy::Atom)))
            }
            ExprCont::BagCard => {
                let (_, rn) = sort_fn_dom_ran(g, &st.pop_val()?)?;
                if !sort_non_int_key(g, &rn) {
                    return None;
                }
                st.push_val(SortTy::Atom)
            }
            ExprCont::BagOfAllBody(f) => {
                let (dm, rn) = sort_fn_dom_ran(g, &st.pop_val()?)?;
                if !sort_non_int_key(g, &rn) {
                    return None;
                }
                st.env.push(dm);
                st.work.push(Step::FinishExpr(ExprCont::BagOfAllFinish));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Expr(f));
                Some(())
            }
            ExprCont::BagOfAllFinish => {
                let ft = st.pop_val()?;
                if ft.is_top() {
                    return None;
                }
                st.push_val(SortTy::Fn(Box::new(ft), Box::new(SortTy::Atom)))
            }
            ExprCont::FoldBag(op) => {
                let baset = st.pop_val()?;
                let (dm, rn) = sort_fn_dom_ran(g, &st.pop_val()?)?;
                if !sort_non_int_key(g, &rn) {
                    return None;
                }
                let out = self.check_ac_combine(op, &baset, &dm)?;
                st.push_val(out)
            }
            _ => self.finish_expr_control_rec(cont, st),
        }
    }

    fn finish_expr_control_rec(&self, cont: ExprCont, st: &mut EvalState) -> Option<()> {
        let g = self.group_is_int;
        match cont {
            ExprCont::LetBindBody(body) => {
                let vt = st.pop_val()?;
                st.env.push(vt);
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Expr(body));
                Some(())
            }
            ExprCont::PushAtom => st.push_val(SortTy::Atom),
            ExprCont::AtomOp(n) => {
                let ts = st.drain_vals(n)?;
                if !ts.iter().all(|t| sort_non_int_key(g, t)) {
                    return None;
                }
                st.push_val(SortTy::Atom)
            }
            ExprCont::AtomSetOp(n) => {
                let ts = st.drain_vals(n)?;
                if !ts.iter().all(|t| sort_non_int_key(g, t)) {
                    return None;
                }
                st.push_val(SortTy::Set(Box::new(SortTy::Atom)))
            }
            ExprCont::AtomSetAgg => {
                let e = sort_set_elem(&st.pop_val()?)?;
                if !sort_non_int_key(g, &e) {
                    return None;
                }
                st.push_val(SortTy::Atom)
            }
            ExprCont::ChoosePred(pred) => {
                let e = sort_set_elem(&st.pop_val()?)?;
                if !sort_non_int_key(g, &e) {
                    return None;
                }
                st.push_val(e.clone())?;
                st.env.push(e);
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Form(pred));
                Some(())
            }
            ExprCont::FixSet1(step) => {
                let it = st.pop_val()?;
                st.push_val(it.clone())?;
                st.env.push(it);
                st.work.push(Step::FinishExpr(ExprCont::FixSet2(step)));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Expr(step));
                Some(())
            }
            ExprCont::FixSet2(step) => {
                let s1 = st.pop_val()?;
                let it = st.pop_val()?;
                let acc = sort_join(g, &it, &s1);
                if acc.is_top() {
                    return None;
                }
                st.push_val(acc.clone())?;
                st.env.push(acc);
                st.work.push(Step::FinishExpr(ExprCont::JoinNonTop));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Expr(step));
                Some(())
            }
            ExprCont::IterRec1 { cond, step, base } => {
                let it = st.pop_val()?;
                st.push_val(it.clone())?;
                st.env.push(it);
                st.work.push(Step::FinishExpr(ExprCont::IterRec2 { cond, step, base }));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Expr(base));
                st.work.push(Step::Expr(step));
                st.work.push(Step::Form(cond));
                Some(())
            }
            ExprCont::IterRec2 { cond, step, base } => {
                let bt = st.pop_val()?;
                let st_ty = st.pop_val()?;
                let it = st.pop_val()?;
                let x = sort_join(g, &it, &st_ty);
                if x.is_top() || bt.is_top() {
                    return None;
                }
                st.push_val(bt)?;
                st.push_val(x.clone())?;
                st.env.push(x);
                st.work.push(Step::FinishExpr(ExprCont::IterRec3));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::Expr(base));
                st.work.push(Step::Expr(step));
                st.work.push(Step::Form(cond));
                Some(())
            }
            ExprCont::IterRec3 => {
                let bt2 = st.pop_val()?;
                let st2 = st.pop_val()?;
                let x = st.pop_val()?;
                let bt = st.pop_val()?;
                let x2 = sort_join(g, &x, &st2);
                let res = sort_join(g, &bt, &bt2);
                if x2.is_top() || res.is_top() {
                    return None;
                }
                st.push_val(res)
            }
            ExprCont::LetRec1(body) => {
                let it = st.pop_val()?;
                st.push_val(it.clone())?;
                st.rec_stack.push(Some((it.clone(), SortTy::Bot)));
                st.env.push(it);
                st.work.push(Step::FinishExpr(ExprCont::LetRec2(body)));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::PopRec);
                st.work.push(Step::Expr(body));
                Some(())
            }
            ExprCont::LetRec2(body) => {
                let rt1 = st.pop_val()?;
                let it = st.pop_val()?;
                if rt1.is_top() {
                    return None;
                }
                st.push_val(rt1.clone())?;
                st.rec_stack.push(Some((it.clone(), rt1)));
                st.env.push(it);
                st.work.push(Step::FinishExpr(ExprCont::JoinNonTop));
                st.work.push(Step::PopEnv(1));
                st.work.push(Step::PopRec);
                st.work.push(Step::Expr(body));
                Some(())
            }
            ExprCont::RecCall => {
                let actual_ty = st.pop_val()?;
                let (arg_ty, ret_ty) = st.current_rec()?;
                let j = sort_join(g, arg_ty, &actual_ty);
                if !sort_compatible(g, arg_ty, &actual_ty) || j.is_top() {
                    return None;
                }
                let out = ret_ty.clone();
                st.push_val(out)
            }
            _ => None,
        }
    }

    fn check_ac_combine(&self, op: AcOpKind, base_ty: &SortTy, item_ty: &SortTy) -> Option<SortTy> {
        let g = self.group_is_int;
        match op {
            AcOpKind::IntAdd | AcOpKind::IntMul | AcOpKind::IntMax | AcOpKind::IntMin | AcOpKind::BoolAnd | AcOpKind::BoolOr => {
                (sort_non_int_key(g, base_ty) && sort_non_int_key(g, item_ty)).then_some(SortTy::Atom)
            }
            AcOpKind::SetCup | AcOpKind::SetCap => {
                let be = sort_set_elem(base_ty)?;
                let ee = sort_set_elem(item_ty)?;
                if !sort_compatible(g, &be, &ee) {
                    return None;
                }
                let j = sort_join(g, &be, &ee);
                (!j.is_top()).then(|| SortTy::Set(Box::new(j)))
            }
        }
    }
}

fn push_un(st: &mut EvalState, cont: ExprCont, a: ExprId) {
    st.work.push(Step::FinishExpr(cont));
    st.work.push(Step::Expr(a));
}

fn push_bin(st: &mut EvalState, cont: ExprCont, a: ExprId, b: ExprId) {
    st.work.push(Step::FinishExpr(cont));
    st.work.push(Step::Expr(b));
    st.work.push(Step::Expr(a));
}
