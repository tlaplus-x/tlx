//! Shared flat-arena `EquivRule` IR (`RuleIr`) owned by `equiv_sym` (`ARCH-07`,
//! `CODE-08`).
//!
//! `LowerCtx` constructs typed `RuleExpr` / `RuleForm` / `RuleSetPred` nodes
//! directly into this arena; both `sort_check` (exact Rust mirror of Lean
//! `checkModelSorts`) and [`render`] (iterative Lean source emitter) consume the
//! exact same nodes with O(1) call-stack depth for building, validating,
//! rendering, and dropping.

mod render;

pub(in crate::optimize::phase) use render::write_group_mask;

use super::GroupMask;
use crate::optimize::phase::sym_norm::AcOpKind;

const MAX_IR_NODES: usize = 120_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) struct ExprId(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) struct FormId(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) struct SetPredId(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum RuleVar {
    State(usize),
    Const(usize),
}

#[derive(Debug, Default)]
pub(in crate::optimize::phase) struct RuleIr {
    exprs: Vec<RuleExpr>,
    forms: Vec<RuleForm>,
    set_preds: Vec<RuleSetPred>,
}

impl RuleIr {
    pub(in crate::optimize::phase) fn new() -> Self {
        Self::default()
    }

    fn total_nodes(&self) -> usize {
        self.exprs.len() + self.forms.len() + self.set_preds.len()
    }

    pub(in crate::optimize::phase) fn push_expr(&mut self, e: RuleExpr) -> Option<ExprId> {
        if self.total_nodes() >= MAX_IR_NODES {
            return None;
        }
        let id = u32::try_from(self.exprs.len()).ok()?;
        self.exprs.push(e);
        Some(ExprId(id))
    }

    pub(in crate::optimize::phase) fn push_form(&mut self, f: RuleForm) -> Option<FormId> {
        if self.total_nodes() >= MAX_IR_NODES {
            return None;
        }
        let id = u32::try_from(self.forms.len()).ok()?;
        self.forms.push(f);
        Some(FormId(id))
    }

    pub(in crate::optimize::phase) fn push_set_pred(&mut self, s: RuleSetPred) -> Option<SetPredId> {
        if self.total_nodes() >= MAX_IR_NODES {
            return None;
        }
        let id = u32::try_from(self.set_preds.len()).ok()?;
        self.set_preds.push(s);
        Some(SetPredId(id))
    }

    pub(in crate::optimize::phase) fn expr(&self, id: ExprId) -> &RuleExpr {
        &self.exprs[id.0 as usize]
    }

    pub(in crate::optimize::phase) fn form(&self, id: FormId) -> &RuleForm {
        &self.forms[id.0 as usize]
    }

    pub(in crate::optimize::phase) fn set_pred(&self, id: SetPredId) -> &RuleSetPred {
        &self.set_preds[id.0 as usize]
    }

    pub(in crate::optimize::phase) fn fold_form_conj(&mut self, forms: impl IntoIterator<Item = FormId>) -> Option<FormId> {
        let mut it = forms.into_iter();
        let Some(first) = it.next() else {
            return self.push_form(RuleForm::Truth(true));
        };
        let mut acc = first;
        for f in it {
            acc = self.push_form(RuleForm::Conj(acc, f))?;
        }
        Some(acc)
    }
}

#[derive(Debug)]
pub(in crate::optimize::phase) enum RuleExpr {
    #[allow(dead_code)] // retained for 1-to-1 parity with `EquivRule.Expr.err`
    Err,
    Atom(usize),
    Var(RuleVar),
    PrimeVar(RuleVar),
    LocalVar(usize),
    GroupSet(GroupMask),
    SeqLit(Vec<ExprId>),
    SetEnum(Vec<ExprId>),
    RecLit(Vec<(usize, ExprId)>),
    ColonGt(ExprId, ExprId),
    AtAt(ExprId, ExprId),
    FnApp(ExprId, ExprId),
    Domain(ExprId),
    Except(ExprId, ExprId, ExprId),
    FnConstruct(ExprId, ExprId),
    SetFilter(ExprId, FormId),
    SetMap(ExprId, ExprId),
    Cup(ExprId, ExprId),
    Cap(ExprId, ExprId),
    SetMinus(ExprId, ExprId),
    Union(ExprId),
    Powerset(ExprId),
    Cartesian(Vec<ExprId>),
    FnSet(ExprId, ExprId),
    RecSet(Vec<(usize, ExprId)>),
    Card(ExprId),
    Len(ExprId),
    Head(ExprId),
    Tail(ExprId),
    Append(ExprId, ExprId),
    Concat(ExprId, ExprId),
    Subseq(ExprId, ExprId, ExprId),
    SelectSeq(ExprId, FormId),
    FoldSeq {
        right: bool,
        on_domain: bool,
        seq: ExprId,
        base: ExprId,
        step: ExprId,
    },
    FoldSetAC {
        op: AcOpKind,
        dom: ExprId,
        base: ExprId,
        elem: ExprId,
    },
    CopiesIn(ExprId, ExprId),
    BagCup(ExprId, ExprId),
    BagDiff(ExprId, ExprId),
    BagUnion(ExprId),
    BagCard(ExprId),
    BagOfAll(ExprId, ExprId),
    FoldBag {
        op: AcOpKind,
        bag: ExprId,
        base: ExprId,
    },
    Ite(FormId, ExprId, ExprId),
    LetBind(ExprId, ExprId),
    OfForm(FormId),
    AtomOp {
        id: usize,
        args: Vec<ExprId>,
    },
    AtomSetOp {
        id: usize,
        args: Vec<ExprId>,
    },
    AtomSetAgg {
        id: usize,
        set: ExprId,
    },
    #[allow(dead_code)] // retained for 1-to-1 parity with `EquivRule.Expr.atomChoose`
    AtomChoose(ExprId, FormId),
    ChooseKeyFree(ExprId, FormId),
    FixSet {
        bound: u32,
        init: ExprId,
        step: ExprId,
    },
    IterRec {
        fuel: u32,
        init: ExprId,
        cond: FormId,
        step: ExprId,
        base: ExprId,
    },
    LetRec {
        fuel: u32,
        init: ExprId,
        body: ExprId,
    },
    RecCall(ExprId),
}

#[derive(Debug)]
pub(in crate::optimize::phase) enum RuleForm {
    Truth(bool),
    OfExpr(ExprId),
    Eq(ExprId, ExprId),
    Mem(ExprId, SetPredId),
    SubsetEq(ExprId, SetPredId),
    IsFiniteSet(ExprId),
    IsABag(ExprId),
    BagIn(ExprId, ExprId),
    SqSubseteq(ExprId, ExprId),
    Conj(FormId, FormId),
    Disj(FormId, FormId),
    Neg(FormId),
    Impl(FormId, FormId),
    Iff(FormId, FormId),
    Ite(FormId, FormId, FormId),
    LetBind(ExprId, FormId),
    All(SetPredId, FormId),
    Some(SetPredId, FormId),
    AtomRel { id: usize, args: Vec<ExprId> },
}

#[derive(Debug)]
pub(in crate::optimize::phase) enum RuleSetPred {
    Expr(ExprId),
    AtomPred(usize),
    Group(GroupMask),
    Enum(Vec<ExprId>),
    Cup(SetPredId, SetPredId),
    Cap(SetPredId, SetPredId),
    Diff(SetPredId, SetPredId),
    Subset(SetPredId),
    Seq(SetPredId),
    Times(Vec<SetPredId>),
    FnSet(SetPredId, SetPredId),
    RecSet(Vec<(usize, SetPredId)>),
    Filter(SetPredId, FormId),
}
