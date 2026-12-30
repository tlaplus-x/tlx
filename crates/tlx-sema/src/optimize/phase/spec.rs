//! Check specifications and automatic-symmetry bounds shared by every
//! structural projection.

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::sync::Arc;

use crate::hir::Expr;

use super::ordered::OrderedPlan;

/// The largest automatic-symmetry product order (`7!`) the equivariant
/// and choice certificate emitters accept, and the largest factor (number of
/// model values) they accept. `tlx-cli` applies no larger group, and the
/// runtime canonicalizes these disjoint products without enumerating `|G|`
/// permutations, so the bound is the certificate/search cost, not the
/// per-state canonicalization cost.
pub const AUTOSYM_MAX_ORDER: u128 = 5040;
pub const AUTOSYM_MAX_KEYS: usize = 7;

/// The largest number of factors in an automatic-symmetry product: one bit per
/// factor in the emitters' `GroupMask`.
pub const AUTOSYM_MAX_GROUPS: usize = 16;

/// Maximum order (`6!`) and moved-atom universe size accepted by the
/// constant-stabilizing subgroup certificate emitter (`SubgroupSymCertificate.lean`),
/// matching the explicit runtime canonicalizer's bounded subgroup budget.
pub const SUBGROUP_MAX_ORDER: u128 = 720;
pub const SUBGROUP_MAX_UNIVERSE: usize = 24;

/// Atom kind of one full permutation group factor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SymGroupKind {
    /// Permutes `ModelValue` atoms.
    Model,
    /// Permutes opaque `String` scalarset atoms (never record field names).
    Str,
    /// Permutes sort-separated `Int` scalarset atoms (only at certified `IntKey` positions).
    Int,
}

/// One typed full permutation group factor (`Model`, opaque `Str`, or sort-separated `Int`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymGroup {
    pub kind: SymGroupKind,
    pub keys: Vec<String>,
    /// Optional 0-ary root-module definition name (e.g., `Proc == 1..N`) whose
    /// closed constant integer set equals `keys`. Only valid when `kind == SymGroupKind::Int`.
    pub source_def: Option<String>,
}

impl SymGroup {
    pub fn model(keys: Vec<String>) -> Self {
        Self { kind: SymGroupKind::Model, keys, source_def: None }
    }

    pub fn str(keys: Vec<String>) -> Self {
        Self { kind: SymGroupKind::Str, keys, source_def: None }
    }

    pub fn int(keys: Vec<i32>) -> Self {
        Self { kind: SymGroupKind::Int, keys: keys.into_iter().map(|k| k.to_string()).collect(), source_def: None }
    }

    pub fn int_def(def_name: impl Into<String>, keys: Vec<i32>) -> Self {
        Self { kind: SymGroupKind::Int, keys: keys.into_iter().map(|k| k.to_string()).collect(), source_def: Some(def_name.into()) }
    }

    /// Number of scalarset atoms in this group.
    pub fn atom_count(&self) -> usize {
        self.keys.len()
    }

    /// Parse and validate integer keys when `self.kind == SymGroupKind::Int`.
    /// Returns `None` for non-`Int` groups, unparseable keys, or duplicate
    /// integer values (e.g. `"1"` and `"01"`).
    pub fn parsed_int_keys(&self) -> Option<Vec<i32>> {
        if self.kind != SymGroupKind::Int {
            return None;
        }
        let mut out = Vec::with_capacity(self.keys.len());
        let mut seen = HashSet::with_capacity(self.keys.len());
        for raw in &self.keys {
            let val = raw.parse::<i32>().ok()?;
            if !seen.insert(val) {
                return None;
            }
            out.push(val);
        }
        Some(out)
    }

    /// Validate that `source_def` is only present (and non-empty) on `Int`
    /// groups and that all keys are well-formed and distinct for `self.kind`.
    pub fn has_valid_keys(&self) -> bool {
        if self.kind != SymGroupKind::Int && self.source_def.is_some() {
            return false;
        }
        if self.source_def.as_deref().is_some_and(str::is_empty) {
            return false;
        }
        match self.kind {
            SymGroupKind::Model | SymGroupKind::Str => {
                let mut seen = HashSet::with_capacity(self.keys.len());
                self.keys.iter().all(|k| seen.insert(k.as_str()))
            }
            SymGroupKind::Int => self.parsed_int_keys().is_some(),
        }
    }

    /// Convert validated keys into typed `domain::Atom`s across `Model`,
    /// `Str`, and `Int` groups. Returns `None` if [`Self::has_valid_keys`] fails.
    pub(in crate::optimize::phase) fn to_atoms(&self) -> Option<Vec<super::domain::Atom>> {
        if !self.has_valid_keys() {
            return None;
        }
        match self.kind {
            SymGroupKind::Model => Some(self.keys.iter().map(|k| super::domain::Atom::Model(k.as_str().into())).collect()),
            SymGroupKind::Str => Some(self.keys.iter().map(|k| super::domain::Atom::Str(k.as_str().into())).collect()),
            SymGroupKind::Int => Some(self.parsed_int_keys()?.into_iter().map(|n| super::domain::Atom::Num(i128::from(n))).collect()),
        }
    }
}

/// Verified per-variable position-directed scalarset layout produced by
/// `sym_totality` for sort-separated `Int` scalarsets.
///
/// Only `IntKey(group_idx)` positions may permute `Value::Int` values; every
/// other `Value::Int` position is treated as `Plain` (never permuted).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScalarsetLayout {
    /// Contains no `Int` scalarset position anywhere inside this subtree.
    Plain,
    /// A scalar `Value::Int` belonging strictly to the single `Int` scalarset
    /// group at index `group_idx`.
    IntKey(u16),
    /// A set whose elements follow the inner layout.
    Set(Box<ScalarsetLayout>),
    /// A sequence (`1..n`) whose elements follow the inner layout.
    Seq(Box<ScalarsetLayout>),
    /// A fixed-length tuple.
    Tuple(Vec<ScalarsetLayout>),
    /// A fixed-field record.
    Record(BTreeMap<Arc<str>, ScalarsetLayout>),
    /// A finite function `[dom -> range]`.
    Func { dom: Box<ScalarsetLayout>, range: Box<ScalarsetLayout> },
    /// A finite union of distinct structural layouts (at most one arm accepts `Value::Int`).
    Union(Vec<ScalarsetLayout>),
}

impl ScalarsetLayout {
    pub fn has_int_key(&self) -> bool {
        match self {
            Self::Plain => false,
            Self::IntKey(_) => true,
            Self::Set(e) | Self::Seq(e) => e.has_int_key(),
            Self::Tuple(ts) | Self::Union(ts) => ts.iter().any(Self::has_int_key),
            Self::Record(fs) => fs.values().any(Self::has_int_key),
            Self::Func { dom, range } => dom.has_int_key() || range.has_int_key(),
        }
    }

    pub fn normalize(self) -> Self {
        if !self.has_int_key() {
            return Self::Plain;
        }
        match self {
            Self::Plain | Self::IntKey(_) => self,
            Self::Set(e) => Self::Set(Box::new(e.normalize())),
            Self::Seq(e) => Self::Seq(Box::new(e.normalize())),
            Self::Tuple(ts) => Self::Tuple(ts.into_iter().map(Self::normalize).collect()),
            Self::Record(fs) => Self::Record(fs.into_iter().map(|(k, v)| (k, v.normalize())).collect()),
            Self::Func { dom, range } => Self::Func { dom: Box::new(dom.normalize()), range: Box::new(range.normalize()) },
            Self::Union(arms) => Self::Union(arms.into_iter().map(Self::normalize).collect()),
        }
    }
}

/// Exhaustive typed family of every connected rule-IR Lean certificate emitted
/// by `tlx-sema::optimize`, carried from the emitter through `InterpModel` to
/// both [`crate::optimize::projection_lean`] and CLI proof coverage reporting
/// without scraping rendered Lean text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProofCertKind {
    /// Unobserved-variable / record-field erasure (`GeneratedErasure`).
    Erasure,
    /// Unobserved/intra-step scratch erasure for temporal specs (`GeneratedErasedTemporal`).
    ErasedTemporal,
    /// Phase-dependent dead-field projection (`GeneratedField`).
    PhaseField,
    /// Sequence-length projection (`GeneratedLength`).
    SequenceLength,
    /// Finite history summary projection (`GeneratedHistory`).
    History,
    /// Relative-age or composed age+history projection (`GeneratedAge` / `GeneratedAgeHistory`).
    RelativeAge,
    /// Ordered allocation or live-version projection (`GeneratedOrdered` / `GeneratedNested` / `GeneratedLive`).
    OrderedAllocation,
    /// Threshold-counter saturation projection (`GeneratedThresholdCounter`).
    ThresholdCounter,
    /// Well-founded tau-confluence action prioritization (`GeneratedConfluence`).
    Confluence,
    /// Composed tau-confluence prioritization × symmetry (`GeneratedConfluenceSymmetry`).
    ConfluenceSymmetry,
    /// Generic recursive equivariant value symmetry (`GeneratedEquivSymmetry`).
    EquivSymmetry,
    /// Constant-stabilizing permutation subgroup symmetry (`GeneratedSubgroupSymmetry`).
    SubgroupSymmetry,
    /// Choice-irrelevant `CHOOSE` symmetry (`GeneratedChooseSymmetry`).
    ChooseSymmetry,
    /// Keyed functional-dependency `CHOOSE` symmetry (`GeneratedKeyedChooseSymmetry`).
    KeyedChooseSymmetry,
    /// Fresh-slot allocator orbit-simulation symmetry (`GeneratedFreshAllocSymmetry`),
    /// optionally composed with an omitting reconstructible tuple `VIEW`.
    FreshAllocSymmetry,
    /// Full-group temporal equivariant symmetry (`GeneratedTemporalSymmetry`).
    TemporalSymmetry,
    /// Constant-stabilizing temporal subgroup symmetry (`GeneratedTemporalSubgroupSymmetry`).
    TemporalSubgroupSymmetry,
    /// Error-equivariant partial temporal symmetry (`GeneratedPartialTemporalSymmetry`).
    PartialTemporalSymmetry,
    /// Error-equivariant partial temporal subgroup symmetry (`GeneratedPartialTemporalSubgroupSymmetry`).
    PartialTemporalSubgroupSymmetry,
    /// Composed erasure × equivariant symmetry (`GeneratedErasedEquivSymmetry`).
    ErasedEquivSymmetry,
    /// Composed phase-field projection × equivariant symmetry (`GeneratedFieldSymmetry`).
    FieldSymmetry,
    /// Composed threshold-counter projection × equivariant symmetry (`GeneratedThresholdSymmetry`).
    ThresholdSymmetry,
    /// Zero-regress monotonic sweep-line progress measure (`GeneratedSweepLine`).
    SweepLine,
    /// Inductively determined derived-state projection (`GeneratedDerivedState`).
    DerivedState,
    /// Sequentially composed `DerivedState -> Erasure -> PhaseField` projection (`GeneratedSequentialProjection`).
    SequentialProjection,
    /// Sequentially composed `DerivedState -> Erasure -> PhaseField -> OrbitQuotient` (`GeneratedSequentialSymmetry`).
    SequentialSymmetry,
    /// Konnov–Widder sender-anonymous message-counting projection for safety specs (`GeneratedMessageCount`).
    MessageCount,
    /// Konnov–Widder sender-anonymous message-counting projection for temporal specs (`GeneratedMessageCount`).
    MessageCountTemporal,
    /// Composed Konnov–Widder message-counting × equivariant symmetry (`GeneratedMessageCountSymmetry`).
    MessageCountSymmetry,
    /// Composed Konnov–Widder message-counting × temporal equivariant symmetry (`GeneratedMessageCountTemporalSymmetry`).
    MessageCountTemporalSymmetry,
}

impl ProofCertKind {
    /// Every variant of [`ProofCertKind`], for exhaustive coverage tests.
    pub const ALL: [Self; 30] = [
        Self::Erasure,
        Self::ErasedTemporal,
        Self::PhaseField,
        Self::SequenceLength,
        Self::History,
        Self::RelativeAge,
        Self::OrderedAllocation,
        Self::ThresholdCounter,
        Self::Confluence,
        Self::ConfluenceSymmetry,
        Self::EquivSymmetry,
        Self::SubgroupSymmetry,
        Self::ChooseSymmetry,
        Self::KeyedChooseSymmetry,
        Self::FreshAllocSymmetry,
        Self::TemporalSymmetry,
        Self::TemporalSubgroupSymmetry,
        Self::PartialTemporalSymmetry,
        Self::PartialTemporalSubgroupSymmetry,
        Self::ErasedEquivSymmetry,
        Self::FieldSymmetry,
        Self::ThresholdSymmetry,
        Self::SweepLine,
        Self::DerivedState,
        Self::SequentialProjection,
        Self::SequentialSymmetry,
        Self::MessageCount,
        Self::MessageCountTemporal,
        Self::MessageCountSymmetry,
        Self::MessageCountTemporalSymmetry,
    ];

    /// Whether this certificate proves liveness soundness on the recorded
    /// quotient behavior graph.
    pub fn is_temporal(self) -> bool {
        matches!(
            self,
            Self::ErasedTemporal
                | Self::TemporalSymmetry
                | Self::TemporalSubgroupSymmetry
                | Self::PartialTemporalSymmetry
                | Self::PartialTemporalSubgroupSymmetry
                | Self::MessageCountTemporal
                | Self::MessageCountTemporalSymmetry
        )
    }

    /// Whether this certificate proves orbit simulation (not pointwise
    /// equivariance) on `Next` transitions.
    pub fn is_orbit_simulation(self) -> bool {
        matches!(self, Self::FreshAllocSymmetry)
    }

    /// Whether this certificate covers the installed symmetry group (standalone
    /// or composed with a projection/confluence reduction), as opposed to a
    /// projection-only certificate over an uncertified declared `.cfg` `SYMMETRY`.
    pub fn covers_symmetry(self) -> bool {
        match self {
            Self::Erasure
            | Self::ErasedTemporal
            | Self::PhaseField
            | Self::SequenceLength
            | Self::History
            | Self::RelativeAge
            | Self::OrderedAllocation
            | Self::ThresholdCounter
            | Self::Confluence
            | Self::SweepLine
            | Self::DerivedState
            | Self::SequentialProjection
            | Self::MessageCount
            | Self::MessageCountTemporal => false,
            Self::ConfluenceSymmetry
            | Self::EquivSymmetry
            | Self::SubgroupSymmetry
            | Self::ChooseSymmetry
            | Self::KeyedChooseSymmetry
            | Self::FreshAllocSymmetry
            | Self::TemporalSymmetry
            | Self::TemporalSubgroupSymmetry
            | Self::PartialTemporalSymmetry
            | Self::PartialTemporalSubgroupSymmetry
            | Self::ErasedEquivSymmetry
            | Self::FieldSymmetry
            | Self::ThresholdSymmetry
            | Self::SequentialSymmetry
            | Self::MessageCountSymmetry
            | Self::MessageCountTemporalSymmetry => true,
        }
    }
}

/// A connected Lean rule-IR certificate together with its exhaustive
/// [`ProofCertKind`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofCertificate {
    pub kind: ProofCertKind,
    pub lean: String,
}

impl ProofCertificate {
    pub fn new(kind: ProofCertKind, lean: String) -> Self {
        Self { kind, lean }
    }
}

impl std::ops::Deref for ProofCertificate {
    type Target = str;

    fn deref(&self) -> &str {
        &self.lean
    }
}

impl AsRef<str> for ProofCertificate {
    fn as_ref(&self) -> &str {
        &self.lean
    }
}

/// A certified symmetry proof together with its typed [`ProofCertKind`],
/// optional position-directed per-variable concrete layouts (present whenever
/// any `SymGroupKind::Int` group is active), and optional projected `VIEW`
/// layout when the proof certifies a transformed `VIEW` whose structure
/// differs from the concrete state variables (such as message-counting
/// projections).
#[derive(Clone, Debug)]
pub struct CertifiedSymmetry {
    pub kind: ProofCertKind,
    pub certificate: String,
    pub var_layouts: Option<Vec<ScalarsetLayout>>,
    pub view_layout: Option<ScalarsetLayout>,
}

/// A sort-preserving permutation subgroup `G <= prod_i Sym(S_i)` specified by
/// typed disjoint atom sorts and generating permutations.
///
/// Each generator in `generators` has `groups.len()` tables; table `g` is a
/// bijection `0..groups[g].keys.len() -> 0..groups[g].keys.len()` mapping key
/// index `i` to `table[i]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymSubgroup {
    pub groups: Vec<SymGroup>,
    pub generators: Vec<Vec<Vec<usize>>>,
}

impl SymSubgroup {
    /// Construct the full direct product `∏_i Sym(S_i)` over `groups` using
    /// compact generators (adjacent transposition `(0 1)` plus full `n`-cycle
    /// when `n >= 3` per sort). Returns `None` if `groups` is empty or any
    /// factor has fewer than 2 keys.
    pub(in crate::optimize::phase) fn from_full_groups(groups: &[SymGroup]) -> Option<Self> {
        let sizes: Vec<usize> = groups.iter().map(|g| g.keys.len()).collect();
        let generators = full_product_generators(&sizes)?;
        Some(Self { groups: groups.to_vec(), generators })
    }
}

/// Generate a compact generating set (adjacent transposition `(0 1)` plus full
/// `n`-cycle when `n >= 3`, per sort) for the full direct product `∏_i S_{n_i}`.
/// Returns `None` if `sizes` is empty or any factor has fewer than 2 elements.
pub(in crate::optimize::phase) fn full_product_generators(sizes: &[usize]) -> Option<Vec<Vec<Vec<usize>>>> {
    if sizes.is_empty() || sizes.iter().any(|&n| n < 2) {
        return None;
    }
    let identity: Vec<Vec<usize>> = sizes.iter().map(|&n| (0..n).collect()).collect();
    let mut gens = Vec::new();
    for (gi, &n) in sizes.iter().enumerate() {
        let mut swap = identity.clone();
        swap[gi].swap(0, 1);
        gens.push(swap);
        if n >= 3 {
            let mut cycle = identity.clone();
            for (i, slot) in cycle[gi].iter_mut().enumerate() {
                *slot = (i + 1) % n;
            }
            gens.push(cycle);
        }
    }
    Some(gens)
}

/// Compute the exact order of the permutation subgroup generated by flat
/// index permutations over `0..universe` via bounded BFS closure, returning
/// `None` if `|<generators>| > max_order` (or `max_order == 0`).
pub fn bounded_perm_group_order(universe: usize, generators: &[Vec<usize>], max_order: usize) -> Option<usize> {
    if max_order == 0 {
        return None;
    }
    let id: Vec<usize> = (0..universe).collect();
    let mut visited: HashSet<Vec<usize>> = HashSet::from([id.clone()]);
    let mut queue: VecDeque<Vec<usize>> = VecDeque::from([id]);
    while let Some(cur) = queue.pop_front() {
        for gen in generators {
            let next: Vec<usize> = cur.iter().map(|&x| gen[x]).collect();
            if visited.insert(next.clone()) {
                if visited.len() > max_order {
                    return None;
                }
                queue.push_back(next);
            }
        }
    }
    Some(visited.len())
}

/// All safety-level observations and admission constraints checked by `tlx-runtime`.
#[derive(Clone, Copy, Debug, Default)]
pub struct CheckSpec<'a> {
    /// State invariants (`INVARIANT` and `[]P` properties), checked on every Init and Next state.
    pub invariants: &'a [Expr],
    /// State-level `PROPERTY` conjuncts (`init_props`), checked on every Init state.
    pub init_props: &'a [Expr],
    /// State `CONSTRAINT` predicates governing admission into `AdmittedReachable`.
    pub constraints: &'a [Expr],
    /// Action `ACTION_CONSTRAINT` predicates governing transition admission into `AdmittedReachable`.
    pub action_constraints: &'a [Expr],
    /// Action `PROPERTY` conjuncts (`[][A]_sub`), checked on every Next transition from `AdmittedReachable`.
    pub action_props: &'a [Expr],
}

impl<'a> CheckSpec<'a> {
    pub fn invariants_only(invariants: &'a [Expr]) -> Self {
        Self { invariants, ..Self::default() }
    }

    pub fn is_constrained(&self) -> bool {
        !self.init_props.is_empty() || !self.constraints.is_empty() || !self.action_constraints.is_empty() || !self.action_props.is_empty()
    }

    pub fn has_action_checks(&self) -> bool {
        !self.action_constraints.is_empty() || !self.action_props.is_empty()
    }

    pub fn all_state_preds(&self) -> impl Iterator<Item = &'a Expr> {
        self.invariants.iter().chain(self.init_props.iter()).chain(self.constraints.iter())
    }

    pub fn all_exprs(&self) -> impl Iterator<Item = &'a Expr> {
        self.invariants
            .iter()
            .chain(self.init_props.iter())
            .chain(self.constraints.iter())
            .chain(self.action_constraints.iter())
            .chain(self.action_props.iter())
    }

    pub(in crate::optimize::phase) fn state_only(self) -> Option<Self> {
        (!self.has_action_checks()).then_some(self)
    }

    pub(in crate::optimize::phase) fn try_map(self, mut f: impl FnMut(&Expr) -> Option<Expr>) -> Option<OwnedCheckSpec> {
        Some(OwnedCheckSpec {
            invariants: self.invariants.iter().map(&mut f).collect::<Option<_>>()?,
            init_props: self.init_props.iter().map(&mut f).collect::<Option<_>>()?,
            constraints: self.constraints.iter().map(&mut f).collect::<Option<_>>()?,
            action_constraints: self.action_constraints.iter().map(&mut f).collect::<Option<_>>()?,
            action_props: self.action_props.iter().map(&mut f).collect::<Option<_>>()?,
        })
    }
}

/// Lowered observation and constraint strings passed by name into symmetry emitters.
pub(in crate::optimize::phase) struct ObsBundle<'a> {
    pub observation: &'a str,
    pub init_observation: &'a str,
    pub constraint_test: &'a str,
    pub action_constraint_test: &'a str,
    pub action_observation: &'a str,
    pub constrained: bool,
}

/// Owned counterpart of [`CheckSpec`] for normalized predicate vectors.
#[derive(Clone, Debug, Default)]
pub(in crate::optimize::phase) struct OwnedCheckSpec {
    pub invariants: Vec<Expr>,
    pub init_props: Vec<Expr>,
    pub constraints: Vec<Expr>,
    pub action_constraints: Vec<Expr>,
    pub action_props: Vec<Expr>,
}

impl OwnedCheckSpec {
    pub(in crate::optimize::phase) fn as_spec(&self) -> CheckSpec<'_> {
        CheckSpec {
            invariants: &self.invariants,
            init_props: &self.init_props,
            constraints: &self.constraints,
            action_constraints: &self.action_constraints,
            action_props: &self.action_props,
        }
    }
}

/// One individual weak (`WF_v(A)`) or strong (`SF_v(A)`) fairness obligation.
#[derive(Clone, Copy, Debug)]
pub struct TemporalFairness<'a> {
    pub strong: bool,
    /// Step predicate `<<A>>_sub` (`Fair::taken` action atom).
    pub step: &'a Expr,
    /// Optional explicit `ENABLED <<A>>_sub` state predicate when evaluated directly (`StateAtom::Pred`), if any.
    pub enabled_pred: Option<&'a Expr>,
}

/// Temporal verification inputs alongside [`CheckSpec`].
#[derive(Clone, Copy, Debug, Default)]
pub struct TemporalSpec<'a> {
    /// State-level temporal atom predicates (`StateAtom::Pred` entries in `LiveSpec::state_atoms`).
    pub state_atoms: &'a [Expr],
    /// Step-level temporal atom predicates (`LiveSpec::action_atoms`).
    pub action_atoms: &'a [Expr],
    /// Individual weak/strong fairness obligations (`WF_v(A)` / `SF_v(A)`).
    pub fairness: &'a [TemporalFairness<'a>],
}

/// Owned counterpart of [`TemporalFairness`] for normalized predicates.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct OwnedTemporalFairness {
    pub strong: bool,
    pub step: Expr,
    pub enabled_pred: Option<Expr>,
}

/// Owned counterpart of [`TemporalSpec`] for normalized predicate vectors.
#[derive(Clone, Debug, Default)]
pub(in crate::optimize::phase) struct OwnedTemporalSpec {
    pub state_atoms: Vec<Expr>,
    pub action_atoms: Vec<Expr>,
    pub fairness: Vec<OwnedTemporalFairness>,
}

impl<'a> TemporalSpec<'a> {
    pub(in crate::optimize::phase) fn try_map(self, mut f: impl FnMut(&Expr) -> Option<Expr>) -> Option<OwnedTemporalSpec> {
        let state_atoms = self.state_atoms.iter().map(&mut f).collect::<Option<Vec<_>>>()?;
        let action_atoms = self.action_atoms.iter().map(&mut f).collect::<Option<Vec<_>>>()?;
        let mut fairness = Vec::with_capacity(self.fairness.len());
        for fair in self.fairness {
            let step = f(fair.step)?;
            let enabled_pred = match fair.enabled_pred {
                Some(e) => Some(f(e)?),
                None => None,
            };
            fairness.push(OwnedTemporalFairness { strong: fair.strong, step, enabled_pred });
        }
        Some(OwnedTemporalSpec { state_atoms, action_atoms, fairness })
    }
}

/// A checked state-key projection and labels for the information it forgets.
pub struct FieldProjection {
    pub view: Expr,
    pub fields: Vec<String>,
    /// Connected Lean certificate for the supported rule IR, never implicitly verified.
    pub certificate: ProofCertificate,
    /// When present, replaces the identity VIEW with a structural runtime key.
    pub ordered: Option<OrderedPlan>,
    /// When present, describes the projected count-map layout of a certified
    /// message-counting `VIEW` so runtime `Int`-scalarset layout derivation
    /// uses the single `tlx-sema` builder without reverse-engineering HIR.
    pub msg_count_layout: Option<super::msg_count::MsgCountLayoutPlan>,
    /// True when a threshold-counter projection relies on mathematical
    /// natural-number semantics (at least one projected counter is not
    /// statically proved `<= i32::MAX`).
    pub mathematical_counter_arithmetic: bool,
}
