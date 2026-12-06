//! Strongly-typed Rust IR mirroring `TlxOptimization.KeyedFdChooseRule` 1-to-1.
//! Shared by `lower.rs`, `synth.rs`, and `emit.rs`.

use super::super::super::sym_groups::GroupMask;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum FdKeyRef {
    Bound(usize),
    MsgFdKey(usize, usize),
    MsgExtraKey(usize, usize),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct FdLeafSpec {
    pub(super) id: usize,
    pub(super) map_reads: Vec<(usize, Vec<FdKeyRef>)>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum FdDataRef {
    ConstData(usize),
    LocalData(usize),
    MsgFdData(usize, usize),
    MapTrackedData(usize, Vec<FdKeyRef>, usize),
    Leaf(FdLeafSpec),
}

impl FdDataRef {
    pub(super) fn is_val_free(&self) -> bool {
        !matches!(self, Self::Leaf(_))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct FdKeySpec {
    pub(super) sym_keys: Vec<FdKeyRef>,
    pub(super) data_keys: Vec<FdDataRef>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum FdPureTest {
    Truth(bool),
    Leaf(FdLeafSpec),
    KeyEq(FdKeyRef, FdKeyRef),
    InGroup(FdKeyRef, GroupMask),
    InSubset(FdKeyRef, usize),
    MsgTagEq(usize, usize),
    DataEqConst(FdDataRef, usize),
    DataNeqConst(FdDataRef, usize),
    MapEqConst(usize, Vec<FdKeyRef>, usize),
    MsgKeyAbsent(usize, usize, FdKeySpec),
    MsgKeyAgree(usize, usize, FdKeySpec, FdLeafSpec),
    Conj(Box<FdPureTest>, Box<FdPureTest>),
    Disj(Box<FdPureTest>, Box<FdPureTest>),
    Neg(Box<FdPureTest>),
    All(GroupMask, Box<FdPureTest>),
    ExistsKey(GroupMask, Box<FdPureTest>),
    AllSubset(usize, GroupMask, Box<FdPureTest>),
    SomeSubset(usize, GroupMask, Box<FdPureTest>),
    SomeKSubset(GroupMask, usize, Box<FdPureTest>),
    MsgAll(usize, Box<FdPureTest>),
    MsgSome(usize, Box<FdPureTest>),
    BindData(FdDataRef, Box<FdPureTest>),
}

impl FdPureTest {
    pub(super) fn conj_all(mut items: Vec<Self>) -> Self {
        items.retain(|t| !matches!(t, Self::Truth(true)));
        if items.is_empty() {
            return Self::Truth(true);
        }
        items.into_iter().reduce(|a, b| Self::Conj(Box::new(a), Box::new(b))).unwrap()
    }

    pub(super) fn disj_all(mut items: Vec<Self>) -> Self {
        items.retain(|t| !matches!(t, Self::Truth(false)));
        if items.is_empty() {
            return Self::Truth(false);
        }
        items.into_iter().reduce(|a, b| Self::Disj(Box::new(a), Box::new(b))).unwrap()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum FdChoiceExpr {
    Pure(FdLeafSpec),
    ConstVal(usize),
    Ite(FdPureTest, Box<FdChoiceExpr>, Box<FdChoiceExpr>),
    KeyedProj { ms: usize, tag: usize, target_key: FdKeySpec, extra_filter: FdPureTest },
    BindKeyedProj { ms: usize, tag: usize, target_key: FdKeySpec, extra_filter: FdPureTest, body: Box<FdChoiceExpr> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum FdChoiceTest {
    Pure(FdPureTest),
    Conj(Box<FdChoiceTest>, Box<FdChoiceTest>),
    Disj(Box<FdChoiceTest>, Box<FdChoiceTest>),
    Neg(Box<FdChoiceTest>),
    Ite(FdPureTest, Box<FdChoiceTest>, Box<FdChoiceTest>),
    BindKeyedProj { ms: usize, tag: usize, target_key: FdKeySpec, extra_filter: FdPureTest, body: Box<FdChoiceTest> },
}

impl FdChoiceTest {
    pub(super) fn conj_all(mut items: Vec<Self>) -> Self {
        items.retain(|t| !matches!(t, Self::Pure(FdPureTest::Truth(true))));
        if items.is_empty() {
            return Self::Pure(FdPureTest::Truth(true));
        }
        items.into_iter().reduce(|a, b| Self::Conj(Box::new(a), Box::new(b))).unwrap()
    }
}

#[derive(Clone, Debug)]
pub(super) struct MapInitSpec {
    pub(super) init_data_ids: Vec<usize>,
    pub(super) init_val_id: usize,
    pub(super) init_meta_id: usize,
}

#[derive(Clone, Debug)]
pub(super) struct FdInitBranch {
    pub(super) map_inits: Vec<MapInitSpec>,
    pub(super) msg_empty: Vec<bool>,
}

#[derive(Clone, Debug)]
pub(super) enum FdMapWriteKind {
    ConstVal(usize, FdLeafSpec),
    KeepTracked(FdLeafSpec),
    CopyFromMsg(usize, FdLeafSpec),
    General(Vec<FdDataRef>, FdChoiceExpr, FdLeafSpec),
}

#[derive(Clone, Debug)]
pub(super) struct FdMapWrite {
    pub(super) map_id: usize,
    pub(super) key_refs: Vec<FdKeyRef>,
    pub(super) kind: FdMapWriteKind,
}

#[derive(Clone, Debug)]
pub(super) enum FdMsgValSource {
    Expr(FdChoiceExpr),
    FromMapSlot(usize, Vec<FdKeyRef>),
    FromMsg(usize),
}

#[derive(Clone, Debug)]
pub(super) enum FdMsgStep {
    Keep,
    Insert { tag: usize, fd_key: FdKeySpec, extra_keys: Vec<FdKeyRef>, meta_spec: FdLeafSpec, val_src: Box<FdMsgValSource> },
}

#[derive(Clone, Debug)]
pub(super) struct ExtremumBind {
    pub(super) is_max: bool,
    pub(super) ms: usize,
    pub(super) base_data_id: usize,
    pub(super) filter: FdPureTest,
    pub(super) proj_coord: usize,
}

#[derive(Clone, Debug)]
pub(super) struct FdStepBranch {
    pub(super) k_subsets: Vec<(GroupMask, usize)>,
    pub(super) msg_binders: Vec<usize>,
    pub(super) pre_guard: FdPureTest,
    pub(super) extremums: Vec<ExtremumBind>,
    pub(super) mid_guard: FdPureTest,
    pub(super) post_guard: FdChoiceTest,
    pub(super) map_writes: Vec<FdMapWrite>,
    pub(super) msg_steps: Vec<FdMsgStep>,
    pub(super) key_debug: String,
}

pub(super) type ActiveGuard = Option<(usize, usize)>;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct OneShotSpec {
    pub(super) map_id: usize,
    pub(super) fresh_val_id: usize,
    pub(super) ms: usize,
    pub(super) src_tag: usize,
    pub(super) fixed_data_ids: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct SourceFdSpec {
    pub(super) ms: usize,
    pub(super) src_tag: usize,
    pub(super) sym_arity: usize,
    pub(super) active: ActiveGuard,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct ProvMapSpec {
    pub(super) map_id: usize,
    pub(super) sym_key_coords: Vec<usize>,
    pub(super) ms: usize,
    pub(super) src_tag: usize,
    pub(super) active: ActiveGuard,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct DerivedTagSpec {
    pub(super) ms: usize,
    pub(super) dst_tag: usize,
    pub(super) src_tag: usize,
    pub(super) active: ActiveGuard,
}

#[derive(Clone, Debug, Default)]
pub(super) struct FdInvSpec {
    pub(super) one_shots: Vec<OneShotSpec>,
    pub(super) sources: Vec<SourceFdSpec>,
    pub(super) prov_maps: Vec<ProvMapSpec>,
    pub(super) derived: Vec<DerivedTagSpec>,
}
