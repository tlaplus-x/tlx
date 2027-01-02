# Rule-based optimization

The goal of `tlx-sema::optimize` is to reduce the explored state graph while preserving checked
verdicts and genuine counterexamples. Faster expression evaluation is not a state reduction; new
reduction rules require evidence on real specifications, including distinct-state counts and
measured runtime. Commands and options are documented in
[configuration.md](configuration.md#optimization-command); candidate screening and the default-mode
search contract live in [reductions.md](reductions.md).

There are two consumers:

- **Checking reductions (`tlx check`, default mode and `-optimize`).** Default mode applies
  Class-A machine-integer-preserving state projections, tau-confluence prioritization and automatic
  symmetry; `-optimize` opts into the full projection suite. Projections prove a quotient over
  resolved HIR and install an internal `VIEW` that fingerprints only retained state summaries
  (`crates/tlx-eval/src/model/optimization.rs`); default-mode symmetry canonicalizes orbits over
  proven model-value or opaque string scalarset groups (`crates/tlx-cli/src/autosym.rs`). Executable actions and stored representatives remain full
  concrete states, and counterexamples are reconstructed along actual `Init` and `Next` transitions.
- **Finite counter export (`tlx optimize`).** Lowers a restricted scalar counter fragment into a
  typed transition IR, runs cached inductive cleanup and threshold-counter saturation passes,
  validates every step independently, and emits a standalone `Optimized.tla` / `Optimized.cfg` pair
  with a composed Lean certificate. Export does not model-check or transfer verdicts or traces back
  to the source specification; for in-place checking with concrete trace reconstruction and
  arbitrary retained TLA+ state, `tlx check` applies the statically `i32`-bounded
  `threshold-counter-projection` in default mode and `-optimize` adds unbounded saturation.

Opt-in checking permits proved reductions over mathematical integers to eliminate eventual 32-bit
machine overflow on proved clock or allocation frontiers, as specified in
[compat.md section 0](compat.md#0-the-three-tiers). Concrete expressions still use checked 32-bit
arithmetic; encountered runtime errors are never suppressed and arbitrary-precision evaluation is
not enabled. TLC compatibility mode (`-tlc`) bypasses all automatic projections and automatic
symmetry. Unknown or unsupported constructs fail closed, leaving ordinary checking unreduced.

## Proof coverage

Every automatic state reduction — default-mode or opt-in projection, default-mode symmetry, or finite counter
export — must carry a compiler-generated Lean 4 certificate connected to the actual lowered
instance. `InterpModel::project_state`, `tlx_cli::autosym`, and `tlx_cli::optimization` enforce
this gate before installing a reduction or writing exported files. Shared algebra alone, Rust
applicability checks, serialized plans, and bounded state-space tests do not authorize reduction,
and no unproved or runtime-guarded reduction algorithm is kept in the tree. Ordinary checking writes
mandatory Lean before exploration without invoking a Lean verifier; development verification and
negative mutation checks are explicit.

| Reduction | Connected certificate | Current behavior |
|---|---|---|
| Unobserved variables and nested fixed-record leaves | `ErasureCertificate.lean` (`ErasureRule.RecordModel`, safety) and `ErasedTemporalCertificate.lean` (safety + temporal/liveness, over `TemporalLogic.lean`, capped at depth-1 record fields): proved-total pure deterministic initializations and updates (scalars, nested fixed-schema records up to depth `MAX_RECORD_DEPTH = 8` and `MAX_SCHEMA_FIELDS = 64` leaves across `Record`, `:>`, `@@`, multi-step `EXCEPT`, nested `@`, `IF`, total `CASE/OTHER`, `LET`/helper calls, dot and string indexing, and cross-variable or sibling sub-record copies), inductive prefix-tree `RecordSchema` conformance (`schema_invariant`, `project_reconstruct`, `reconstruct_project_valid`, `extract_reconstruct`, `live_sibling_reads_original`, `domain_preserved`, `shadowed_init_defined`, `shadowed_step_defined`, `raw_optimization_correct`), copy cycles, constant record-domain folding (`"f" \in DOMAIN ConstRecord`) and `DOMAIN` rewriting at any schema path, forward-domain `TypeOK` discharge, intra-step primed-scratch erasure (`v' = rhs(C, C')`), and iterative pruning of uncertifiable dead dependency cones; for temporal checking, memoryless overwrite-or-frame updates, kernel-checked fairness subscript soundness (`fairSubPreserved`), and 2-unrolling concrete lasso closure (`reduced_lasso_lifts`) | Enabled in default mode (disabled by `-noproject`) and under `-optimize` |
| Inductively derived state | `DerivedStateCertificate.lean` (`GeneratedDerivedState`, over `PipelineCertificate.lean` + `Rules.lean`): exact reachable-state bijection (`reconstruct_project_of_valid`, `project_reconstruct`, `certificate`, `constrained_certificate`) eliminating whole variables, keyed maps `v[k] = g(C, k)`, and fixed-schema record fields `r.f = f(C)` inductively proved from every `Init` and `Next` branch without trusting user `INVARIANT`s, with kernel-checked (`decide`) dependency/update preservation tables | Class-A `derived-state-projection` enabled in default mode (disabled by `-noproject`) and under `-optimize`; standalone installation is gated on eliminating at least one state-dependent compound/heap-allocated slot and runs after state-merging projections and `tau-confluence` (unchanged constants and scalar-only derived slots still feed downstream `Erasure`/`PhaseField` when they unlock additional reductions) |
| Sequential multi-stage projection | `GeneratedSequentialProjection` and `GeneratedSequentialSymmetry` (composing `DerivedStateCertificate.lean`, `ErasureCertificate.lean`, `FieldCertificate.lean`, `FieldSymCertificate.lean`, `EquivSymCertificate.lean`, and `OrbitQuotient.lean` directly via `Rules.lean`'s `compose` / `composeConstrained` and `PipelineCertificate.lean`'s `liftReachableCertificate`, with zero pairwise certificate files): fuses `DerivedState -> Erasure -> PhaseField` into one projected `VIEW` (with `DerivedState -> Erasure` instantiating `ErasureRule.RecordModel` for nested fixed-record leaf splits, while flat downstream `PhaseField`/`EquivSym` bridges decline partial record splits) and optionally composes `OrbitQuotient` over automatic or active declared `.cfg` `SYMMETRY` | Enabled as `sequential-state-projection` in default mode (disabled by `-noproject`) and under `-optimize`, including over `IdentityTuple` `VIEW`s and active declared `.cfg` `SYMMETRY` (empty declared `SYMMETRY` does not block reductions) |
| Finite history summary | `HistoryCertificate.lean`: seen-set + prefix-monitor summaries; Boolean hole feedback into guards, retained updates, event values and conditional transfers | Enabled as `history-summary-projection` (`-optimize`) |
| Relative ages | `AgeCertificate.lean`: single logical clock, fixed-domain timestamp maps, keep/reset/erase transfers, capped deadlines, `Decision` trees, and `Test.select` finite/dynamic-bound filters and quantifiers | Enabled as `relative-age-projection` (`-optimize`) |
| Combined age/history | `AgeHistoryCertificate.lean`: one relative-age clock and one finite history over a shared retained core, with `Decision` and `Test.select`/`Test.bind` continuations | Enabled under `-optimize`; falls back to standalone age or history when composition declines |
| Ordered allocation | `OrderedCertificate.lean`: one scalar frontier, retained initial anchor, literal nonnegative increments, rank-key equivalence, and constrained action checks over retained core state | Enabled as `ordered-allocation-projection` (`-optimize`) |
| Nested ordered allocation | `NestedCertificate.lean` + `NestedRank.lean`: multiple independent frontier families across fixed records, tuples and finite-domain maps, with constrained action checks over retained core state | Enabled under `-optimize` |
| Immutable live versions | `LiveCertificate.lean`: singleton-seeded append-only version table with explicit live-root payload feedback, ranked-table key equivalence, and constrained action checks over retained core state | Enabled under `-optimize` |
| Sequence length | `LengthCertificate.lean`: multiple sequences, tuple/copy/append/conditional transfers, and current-length feedback | Enabled as `sequence-length-projection` (`-optimize`) |
| Phase-dependent fields | `FieldCertificate.lean`: finite control phases over records, fixed-domain maps of records, scalar phase variables with scalar companions, or fixed-domain phase maps with parallel companion maps; whole-record/`EXCEPT`/singleton-`FnConstruct` transfers; phase-indexed observations (`observed : P → F → Bool`), per-slot monomorphic sentinels, kernel-checked (`decide`) liveness tables, and constrained action checks over both endpoints | Class-A merge-witnessed subset enabled in default mode (disabled by `-noproject`); full rule under `-optimize` |
| Threshold counters | `ThresholdCounterCertificate.lean`: one or more monotone/resettable scalar natural counters or fixed-domain per-actor counter maps `[Actor -> Nat]` saturated in `VIEW` at `min(n_i, cap_i)` alongside arbitrary retained TLA+ state, with constrained state checks and counter-independent action checks | Statically `i32`-bounded subset enabled in default mode (disabled by `-noproject`); mathematical-integer saturation under `-optimize` |
| Message-count projection | `MessageCountCertificate.lean` (standalone `GeneratedMessageCount`, over `FiniteBagPrelude.lean`, `PipelineCertificate.lean`, `TemporalLogic.lean`, and `TemporalProjection.lean`) and `MessageCountSymCertificate.lean` (composed `GeneratedMessageCountSymmetry` / `GeneratedMessageCountTemporalSymmetry`, over `EquivSymCertificate.lean`, `OrbitQuotient.lean`, `TemporalSymCertificate.lean`, and `TemporalSymBridge.lean`): Konnov–Widder sender-anonymous bucket-count projection for a subset-monotone scalar (`SUBSET Elem`) or indexed (`[Idx -> SUBSET Elem]`) buffer `R ⊆ B` over flat records or direct-arity flat tuples (`MAX_ELEM_FIELDS = 16`, `MAX_TAG_FIELDS = 4`, `MAX_TAG_DOMAIN_SIZE = 64`, `|D_U| >= 2`), covering safety, constrained safety (`CONSTRAINT`, `ACTION_CONSTRAINT`, `[][A]_sub`), deadlocks, and `WF`/`SF` fair temporal liveness with concrete lasso lifting (`reduced_lasso_lifts` standalone; two-stage `quotient_lasso_lifts` composed with full-product `Model`/`Str`/sort-separated `Int` scalarset symmetry + `sorts_valid`) | Class-A merge-witnessed `message-count-projection` enabled in default mode (disabled by `-noproject`) and under `-optimize`, composing directly with automatic or declared `.cfg` symmetry (safety, constrained safety, and fair temporal liveness) when `MessageCountSymCertificate` certifies the installed `VIEW`; otherwise `autosym` races standalone `message-count-projection` against certified symmetry (declared `.cfg` `SYMMETRY` fails closed to verbatim declared search if uncertified) |
| Well-founded tau-confluence prioritization | `ConfluenceCertificate.lean`: deterministic top-level `Next` disjuncts (`tau`) over unconstrained (`System State`) and constrained (`ConstrainedSystem State`) safety models with multi-dimensional flattened `SlotTree` Phase/Data/Nat/Set slots (1D/2D/3D maps and fixed-schema records) that preserve checked invariants (including anti-monotone set invariants under `SetUnion`), state `CONSTRAINT`s, and stutter-accepting `ACTION_CONSTRAINT` / `[][A]_sub` action properties (preserving boundary-check semantics on un-admitted successors), commute with every sibling disjunct (via generalized `guardPhaseAllow` / `guardNatLo` / `guardNatHi` mutual exclusion, disjoint slot footprints, or one-sided right-mover `SetUnion` writes against upward-monotone `MonoGuard` set reads and hoisted non-tau existential witnesses), and strictly decrease a well-founded finite phase-rank or direct/bounded natural-counter measure; evaluated first with remaining disjuncts skipped once a `tau` fires | Enabled in default mode for unconstrained and constrained safety (disabled by `-noproject`) and under `-optimize` |
| Composed tau-confluence × symmetry | `ConfluenceSymCertificate.lean` (`GeneratedConfluenceSymmetry`): lifts well-founded tau-confluence prioritization onto equivariant full-product, declared `.cfg` `SYMMETRY`, and constant-stabilizing subgroup orbit quotients (`EquivRule.OrbitQuotient`) over both `System` and `ConstrainedSystem`, supporting recursive 2D/3D `VarLayout` maps/records, `SetUnion` + `SymMonoGuard`, anti-monotone set invariants, and sort-separated `SymGroupKind::Int` scalarsets (`sorts_valid`), proving orbit-level confluence preservation, invariant/constraint/observation preservation, boundary-check counterexample lifting, and composed `ConfluenceSymmetry` certificates over one shared `SlotModel` | Enabled in default mode (disabled by `-noproject`) and under `-optimize` for unconstrained and constrained safety models with an eligible automatic or declared `.cfg` symmetry group (full product, declared `Permutations(...)`, or constant-stabilizing subgroup over `Model`, `Str`, or sort-separated `Int` scalarsets); direct composition applies only when the joint `GeneratedConfluenceSymmetry` certificate succeeds (declared `.cfg` `SYMMETRY` fails closed to verbatim declared search if uncertified; otherwise `autosym` races tau-confluence against standalone certified symmetry on its bounded probe, where symmetry wins ties and inconclusive probes) |
| Zero-regress sweep-line progress measure | `SweepLineCertificate.lean`: inductive non-negativity (`valid`), per-action algebraic monotonicity (`NatOp` `+ d` / `+ nonneg` / guarded `>=`, `SetOp` `\cup`, `DomOp` function/bag domain growth via `@@` / `DOMAIN v \cup S` / `(+)` / `BagUnion`), clamped additive progress `min(2^32 - 1, sum m_j(s))`, stratum-closed unreachability (`stratum_closed_unreachable`, `admitted_stratum_closed_unreachable`), and generator permutation invariance (`progress_orbit_invariant`) over scalars, record fields, fixed-key/1D/2D maps, map-of-record fields, sets, and finite functions/bags | Enabled as an orthogonal `-optimize` stage (disabled by `-noproject` or `-tlc`) once a bounded BFS witness confirms `>= 2` reachable strata; composes with certified symmetry and state projections whose `VIEW` factors every selected progress component |
| Guard-based stubborn sets & BFS sleep-set POR | `StubbornPorCertificate.lean` (`GeneratedStubbornPor`): multi-dimensional flattened `SlotTree` Phase/Data/Nat/Set footprint and guard analysis (`<= 64` ground actions, with fine-grained guarded-prefix and pure-`IF` action splitting) backed by compact bitmask tables, proving pairwise independence (`independent_diamond` via disjoint footprints, commutative `SetUnion` appends without reads, and non-enabling mutually exclusive guards), NES enabling soundness (`nes_sound` including `SetHasTag` tagged record membership), visibility preservation, symmetry orbit equivariance (`orbit_equivariant`, Emerson–Jha–Peled across `Model`, `Str`, and `Int` groups), standalone BFS sleep-set reachability/deadlock preservation (`sleep_sets_preserve_reachable_and_deadlock`), standalone stubborn-set + GSEA preservation (`stubborn_gsea_preserves_safety_and_deadlock`), and unified combined stubborn-set + multi-arrival BFS sleep-set + delta-wakeup + GSEA cycle-proviso safety/deadlock preservation (`combined_stubborn_sleep_gsea_preserves_safety_and_deadlock` and `constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock`) over both `System` and `ConstrainedSystem` and supported certified quotients | Enabled as an orthogonal `-optimize` stage (disabled by `-noproject`, `-tlc`, or active `tau-confluence`): active stubborn-set reduction (witnessed on a bounded probe by a strict selection whose selected actions admit a non-closed successor while an unselected action admits a distinct transition) takes priority over `sweep-line-progress`, while `sweep-line-progress` takes priority over sleep-sets-only POR (which disables strict stubborn selection at runtime); composes orthogonally with certified symmetry and certified state projections |
| Automatic equivariant symmetry | `EquivSymCertificate.lean` (plus `PartialEval.lean` + `PartialEquivSymCertificate.lean` for error-equivariant `PartialModel`): disjoint products of full groups (2–7 model values, opaque strings, or sort-separated position-typed `Int` scalarsets each, product order `<= 5040`) over closed recursive finite values and keyed state (fixed/mixed maps, scalar/optional key slots, key sets, key-valued/nested maps, single- and multi-key records, bounded sequences/tuples, sets, comprehensions, `KSubset`, fixed-atom stratified `k`-subset constants, `IsInjective`, standard `Bags` multisets `EmptyBag`/`SetToBag`/`BagToSet`/`IsABag`/`BagIn`/`CopiesIn`/`(+)`/`(-)`/`BagUnion`/`\sqsubseteq`/`BagCardinality`/`BagOfAll` plus pure `BagsExt` helpers, commutative-associative finite folds `FoldSet`/`FoldFunction`/`FoldFunctionOnSet`/`MapThenFoldSet`/`FoldBag`/recursive `CHOOSE` `+`/`*`/`\cup`/`\cap` folds, index-ordered sequence folds `FoldSeq`/`FoldLeft`/`FoldRight`/`FoldLeftDomain`/`FoldRightDomain`, and error-equivariant key-free `CHOOSE`/pointer-chasing `IterRec` via `PartialModel` with `error_preserved` and `error_reachable_preserved`) | Enabled in default mode when no non-fold `CHOOSE` over keys is used; delegates `CHOOSE`-bearing models to the choice certificates below |
| Automatic choice-irrelevant symmetry | `ChooseSymCertificate.lean`: disjoint products of full groups (model values or opaque strings) with unique-witness key `CHOOSE`, uniform/constant projected-value `CHOOSE`, and recursive `CHOOSE` integer set-sum folds (`chooseFoldAdd`) | Enabled in default mode when `CHOOSE` is used within this certified subset |
| Automatic constant-hypergraph symmetry | `SubgroupSymCertificate.lean`: constant-stabilizing subgroups (order `<= 720`, universe `<= 24` moved model values, opaque strings, or position-typed `Int` atoms) of the colored constant hypergraph `Aut(C)`, covering coupled multi-sort mappings and cyclic/dihedral ring automorphisms, with `generatorsValid` checked in Lean | Enabled in default mode when `autosym` deduces candidate subgroups and no certified projection or non-retaining tuple `VIEW` is installed (omitting reconstructible tuple `VIEW`s with fresh-slot allocators fall back to `FreshAllocSymCertificate.lean`) |
| Fresh-slot allocator orbit symmetry | `FreshAllocSymCertificate.lean`: orbit-simulation symmetry for injective-memo fresh-slot `CHOOSE` allocators (`S_n` on the allocator pool, optionally coupled with auxiliary `Aut(C)` subgroup generators) and inductively reconstructible omitting tuple `VIEW`s (omitting the memo table and/or transient last-key variable), with arbitrary universally quantified `CHOOSE` tie-breaking (`valRank`) and `.cfg` value/operator/module-scoped overrides (`certificate_with_overrides`) | Enabled in default mode for safety runs when the certified group canonicalizes efficiently (factorized, semi-factorized `H x prod Sym(K_g)` with `|H| <= 16`, or small explicit `|G| <= 16`); larger unfactorized explicit groups stay gated on `-optimize` and record the refusal under `-stats` |
| Automatic temporal symmetry | `TemporalSymCertificate.lean` (total) and `PartialTemporalSymCertificate.lean` (error-equivariant `PartialEval.lean` + `PartialEquivSymCertificate.lean` over `TemporalLogic.lean` and `OrbitQuotient.lean`): Emerson–Sistla equivariant temporal symmetry for disjoint full products (`GeneratedTemporalSymmetry` / `GeneratedPartialTemporalSymmetry`, order `<= 5040`) and constant-stabilizing subgroups (`GeneratedTemporalSubgroupSymmetry` / `GeneratedPartialTemporalSubgroupSymmetry`, order `<= 720`), proving state/action atom equivariance, `WF`/`SF` enabledness invariance, safety/temporal runtime error equivariance (`error_preserved`, `temporal_error_reachable_preserved`), stuttering-closed fair trace projection/lifting, LTL verdict equivalence, and finite-orbit concrete lasso lifting (`quotient_lasso_lifts`) | Enabled in default mode over plain states or full-retention tuple `VIEW`s; `tlx-runtime` records the quotient behavior graph and unrolls counterexample lassos to concrete closure |
| Projection composed with symmetry | `ErasedEquivCertificate.lean`, `FieldSymCertificate.lean`, `ThresholdSymCertificate.lean`, and `MessageCountSymCertificate.lean` (with `OrbitQuotient.lean`, plus `TemporalSymCertificate.lean` / `TemporalSymBridge.lean` for temporal message-count composition): unobserved-variable and inductive nested fixed-record leaf erasure (connecting `partialSchema` and path-bijection tables directly to lowered `EquivRule` init/step branches via `init_matches_schema` / `step_matches_schema`), phase-dependent field masking, in-place threshold-counter saturation, or sender-anonymous message-count projection composed with certified equivariant symmetry (including disjoint products of full model-value, opaque string, or sort-separated position-typed `Int` scalarset groups with `sorts_valid` and `ScalarsetLayout`-guided projection canonicalization) over one shared concrete source model via `Rules.lean`'s `compose` / `composeConstrained` | Enabled when default mode or `-optimize` selects erasure, phase-dependent fields, threshold counters, or message-count projection (including temporal liveness for message-count projection) and the corresponding symmetry certificate matches the exact installed `VIEW` |
| Declared tuple `VIEW` | `EquivSymCertificate.lean` or `ChooseSymCertificate.lean` for a full-retention tuple (a bijection on states); `ErasedEquivCertificate.lean` for a tuple that omits certified-erasable variables; `FreshAllocSymCertificate.lean` for a tuple that omits an inductively reconstructible allocator table and/or transient last-key variable | Enabled in default mode (with the fast-canonicalization guard for `FreshAllocSymCertificate.lean`, unconditional under `-optimize`); computed, duplicated, guard-live, or otherwise uncertifiable views keep the declared `VIEW` search and report the refusal under `-stats` |
| Counter export and cleanup pipeline | `PipelineCertificate.lean`: closed natural-number transition IR, inductive singleton/interval domains, and multi-pass composition | Enabled in `tlx optimize` |

State `CONSTRAINT` predicates, implied-init `PROPERTY` conjuncts, and `.cfg` substitutions are
covered across all certified checking projections and automatic symmetry families via connected
`ConstrainedCertificate` proofs. Besides pure zero-arity `CONSTANT C <- Def`, a certified lowering
applies the pure, non-recursive, arity-preserving **definition overrides** the runtime applies:
`Def <- OtherDef` (including builtin definitions such as `Nat <- BoundedNat`), parameterized
`CONSTANT C(_, ...) <- Def`, and chains `A <- B <- C` (resolved to the terminal definition, cycles
refused). The opaque recursive dependency walk used by the projection rules follows the same
redirects, so an override cannot hide a live variable. Each applied use site is recorded as an
alpha-canonical `defSubstAppliedCanonical` expansion and cross-checked against an independent
re-derivation from `.cfg` (`defSubstDeclared`): Lean checks their equality
(`def_subst_bindings_match`), lifts both the ordinary and constrained certificates across the
binding equality via `const_subst_certificate` / `const_subst_constrained_certificate`
(`def_subst_sound` / `def_subst_constrained_sound`), and bundles them in
`certificate_with_overrides` (including composed constrained certificates such as
`GeneratedFieldSymmetry` and `GeneratedThresholdSymmetry`). A declared expansion that mismatches
what the lowering applied, a cyclic override, or a recursive replacement target refuses
certification. A zero-arity definition the configuration assigns a literal (`Def = value`) is
lowered the same way by the equivariant symmetry emitter: the runtime binds the literal to the
OpDefNode every copy shares, so the certified normalization splices it in as a configured-value
leaf instead of running the shadowed body, and records one obligation per applied use site. The
projection emitters, and module-scoped, doubly-bound, impure, recursive or arity-changing
overrides, remain outside the certified subset. `ACTION_CONSTRAINT`
predicates and `[][A]_sub` action `PROPERTY` conjuncts are additionally covered by
`DerivedStateCertificate`, `ErasureCertificate`, `EquivSymCertificate`, `ChooseSymCertificate`, `FreshAllocSymCertificate`,
`ErasedEquivCertificate`, `FieldCertificate`, `FieldSymCertificate`,
`OrderedCertificate`, `NestedCertificate`, `LiveCertificate`, `ThresholdCounterCertificate`,
`ThresholdSymCertificate`, `MessageCountCertificate`, and `MessageCountSymCertificate` (as well as sequential `GeneratedSequentialProjection` / `GeneratedSequentialSymmetry` compositions)
when every action check factors through the retained representative. `Field` and `FieldSym`
certify checks whose unprimed and primed field reads are recorded, and record each such field
as globally observed so its value survives at both endpoints. `Ordered`, `Nested`, `Live`,
`ThresholdCounter`, and `ThresholdSym` certify checks that read only
retained core state, refusing any read of a projected allocation magnitude, rank pattern,
live-version table, or projected counter. `Length`, `History`, `Age`, and
`AgeHistory` still fail closed when action constraints or action properties are present.
Temporal/liveness properties are certified for memoryless unobserved-variable erasure
(`ErasedTemporalCertificate.lean`) and Konnov–Widder message counting
(`MessageCountCertificate.lean` standalone, and `MessageCountSymCertificate.lean` composed with
equivariant temporal symmetry), and remain outside the other state-projection families; `ALIAS`,
`POSTCONDITION`, `_POSSIBLE`, `Def = value` overrides (which only the equivariant symmetry emitter
lowers), and module-scoped/cyclic/impure/arity-changing `<-` overrides remain outside the certified
projection subset.
Explicit non-identity user `VIEW` declarations retain TLC's contract and decline automatic
projection, while a full-retention bijective `IdentityTuple` `VIEW` (such as `View == <<vars>>`)
is treated identically to no `VIEW` for projections and symmetry. A user `VIEW` that is a
(possibly nested) tuple of distinct state variables may still
compose with **automatic symmetry** in the default mode: a full-retention tuple is certified by the
plain symmetry certificate, and a tuple that omits variables composes certified erasure over the
exact retained tuple. Computed or duplicated views, views that omit guard-live variables, and
non-bijective views under an active declared `SYMMETRY` keep the declared search and report the
refusal under `-stats`. An active declared `.cfg` `SYMMETRY` (without a non-identity `VIEW`) runs
the sequential `DerivedState -> Erasure -> PhaseField` projection pipeline, `message-count-projection`
(for both safety and fair temporal liveness), or `tau-confluence-prioritization`, and composes it with
`OrbitQuotient` when a connected symmetry certificate covers the projected `VIEW` (falling back
to `Erasure`-only or unprojected declared symmetry if certification fails); an empty declared
`SYMMETRY` (evaluating to zero permutations) does not block projections or automatic symmetry.

When `-optimize` runs, `InterpModel::project_state` runs the sequential `DerivedState -> Erasure -> PhaseField`
pass once — installing `unobserved-state-projection` or `sequential-state-projection` when erasure
or composed derived+field stages fire — followed by relative ages
(including combined age/history), standalone finite history, ordered allocation, threshold counters,
standalone phase-dependent fields, message-count projection (`message-count-projection`),
sequence lengths, well-founded tau-confluence
action prioritization (`apply_confluence`), and finally standalone `derived-state-projection`
(a zero-merge reachable bijection) when no state-merging reduction applies, installing the first
candidate that produces a connected certificate; an uncertified candidate never preempts a
certified later rule. For tau-confluence prioritization, a bounded skip
probe (`<= 1,024` states, `<= 20,000` edges, `20 ms`) additionally confirms at least one reachable
state enables both a certified `tau` action and a sibling action so prioritization never installs as
a no-op. Selection is certificate-based; it does not compare state counts between a
reduced and an unreduced search. For the newly enabled action-check cases, and for every
threshold-counter saturation, a certified projection is additionally declined when a **bounded merge
probe** finds no pair of distinct admitted states with the same projected key: a quotient that never
identifies two reachable states cannot reduce the search, so a configuration whose `CONSTRAINT` or
`ACTION_CONSTRAINT` prunes exactly the transitions the quotient would merge stays unreduced instead
of claiming a reduction. A threshold saturation also has a static profitability gate, but that gate
reads `Init`, `Next` branches, and `CONSTRAINT` only; it cannot see a control phase whose guard
keeps a counter below its cap, so the probe is what finally prevents a no-op `VIEW`. Initial states
and successors share one admission path: both budgets are charged while enumerating (at most 4,096
admitted states and 65,536 enumerated states), each admitted state's projected key is compared as
soon as it is generated (only unseen concrete states are queued), and the probe stops at the first
witnessed merge. It is one deterministic BFS from `Init` under the same constraint/action-constraint
admission as the search, it evaluates the candidate projection without installing it, and it
suppresses `-stats` collection and restores the generated-state counter, so it changes no report.
The bound is conservative in one direction: a merge beyond it is not observed and the projection
declines. An evaluation error before a witness also declines the candidate, leaving the ordinary
search to report the error. Apart from the threshold saturation, which always needs a witness, a
configuration without action checks keeps the plain certificate-based selection, and a projection
whose merges do occur within the bound is installed exactly as before. After any state projection and
symmetry group have settled under `-optimize` (when `-noproject` and `-tlc` are off), `tlx`
attempts two orthogonal runtime-hooked stages (mutually exclusive at runtime because `tlx-runtime`
routes `TransitionPor` separately from `SweepLine`): `InterpModel::prepare_stubborn_por`
synthesizes and certifies guard-based stubborn sets and BFS sleep-set POR (`stubborn-por`,
`StubbornPorCertificate.lean`) and `InterpModel::install_sweep_line` synthesizes and certifies a
zero-regress monotonic progress measure (`sweep-line-progress`, `SweepLineCertificate.lean`). When
`stubborn-por` witnesses active stubborn-set pruning on its bounded probe — a reachable admitted
state where strict stubborn selection both admits a non-closed selected successor (passing the GSEA
cycle proviso rather than looping on an already-closed state or self-loop) and excludes an
unselected action that admits a distinct successor — and no `tau-confluence` stage is active,
`stubborn-por` commits; otherwise `sweep-line-progress` runs first when its bounded probe witnesses
at least two reachable strata, falling back to sleep-sets-only `stubborn-por` (with strict stubborn
selection disabled at runtime) when `sweep-line-progress` declines and sleep sets are enabled. Both
install as
orthogonal `ReductionPipeline` stages backed by `tlx_runtime::TransitionPor` /
`tlx_runtime::ProgressMeasure` across both `-interp` and `-compile` (see
[Guard-based stubborn sets and BFS sleep-set POR](#guard-based-stubborn-sets-and-bfs-sleep-set-por)
and [Zero-regress sweep-line progress measures](#zero-regress-sweep-line-progress-measures) for exact
probe bounds, supported patterns, refusals, and TCB).

### Certificate goal and soundness boundary

Lean does not prove that the user's TLA+ specification satisfies its invariants — exhaustive search
in `tlx` still checks the reduced state graph. Instead, each generated file combines embedded Lean 4
rule libraries (`crates/tlx-sema/src/optimize/Rules.lean` and the active `*Certificate.lean`
modules) with compiler-emitted definitions lowered from the configured `.tla` and `.cfg` HIR to
prove **exact safety-quotient equivalence** (`Certificate before after project`):

```lean
structure Certificate {S A : Type}
    (before : System S) (after : System A) (project : S → A) : Prop where
  initial : ∀ a, after.initial a ↔ ∃ s, before.initial s ∧ project s = a
  next    : ∀ s a, after.next (project s) a ↔ ∃ t, before.next s t ∧ project t = a
  observe : ∀ s, before.safe s ↔ after.safe (project s)
```

- **Representative-independent lifting (`∀ s`):** during explicit-state BFS with an internal `VIEW`
  or symmetry quotient, `tlx` retains whichever concrete state `s` arrives first and deduplicates
  later states `s'` with `project s' = project s`. Quantifying `next` over **every** concrete
  representative `s` (rather than `∃ s`) guarantees that expanding from any retained representative
  produces the exact same projected successors, neither dropping reachable paths nor inventing
  spurious transitions.
- **No circular premises or custom axioms:** when a reduction relies on reachability facts (for
  example in `PipelineCertificate.lean` or `ChooseSymCertificate.lean`), Lean proves an inductive
  invariant strictly from `Init` and `Next` — never assuming checked `INVARIANT`s — before
  discharging the shared theorem goals: `certificate`, `optimization_correct` (reachable safety
  `↔`), `specification_correct` (`[Next]_vars` stuttering safety `↔`), `counterexample_lifts`
  (every reduced violation lifts to a reachable concrete violation), and `deadlock_preserved`
  (plain-`Next` deadlock `↔`), plus formal key/orbit equivalence (`runtime_key_equivalent` or
  `orbit_key_equivalent`) where applicable.
- **Constrained safety and action properties (`ConstrainedCertificate`):** when a model declares
  `CONSTRAINT`, `ACTION_CONSTRAINT`, implied-init `PROPERTY`, or `[][A]_sub` action `PROPERTY`
  conjuncts, `Rules.lean` defines `ConstrainedSystem`, `AdmittedReachable`, `ConstrainedSafe`, and
  `ConstrainedCertificate` matching `tlx-runtime`'s exact checking boundary: `INVARIANT` and
  implied-init `PROPERTY` are checked on every `Init` state (even when `!constraint(s)`), `INVARIANT`
  and `[][A]_sub` are checked on every `Next(s, t)` successor of an admitted state `s` (even when
  `!constraint(t)` or `!action_constraint(s, t)`), deadlocks are plain-`Next` deadlocks on admitted
  states, and only admitted states are expanded further. Generated constrained certificates
  additionally discharge `constrained_certificate`, `constrained_optimization_correct`,
  `constrained_init_counterexample_lifts`, `constrained_step_counterexample_lifts`, and
  `admitted_deadlock_preserved` (plus `erasure_constrained_certificate` for composed erasure+symmetry),
  without ever assuming `CONSTRAINT` or `INVARIANT` as an inductive reachability premise.
- **Kernel and non-vacuity audit:** [proofs/check_generated.py](../proofs/check_generated.py) runs
  `lean -t0 -DwarningAsError=true`, restricts `#print axioms` to Lean 4's three standard logical
  axioms (`propext`, `Classical.choice`, `Quot.sound`), and under `--negative` requires Lean to
  reject targeted soundness mutations across every certificate family (including constrained
  `constraint`, `initSafe`, `actionSafe`, and `actionConstraint` obligations when active).

Because Lean verifies the lowered mathematical transition system rather than the Rust binary,
end-to-end soundness relies on five cross-cutting boundaries (alongside each rule's specific
`Refusals & Trusted Computing Base (TCB)` section below):

1. **Rust `.tla`-to-Lean lowering:** parsing (`tlx-front`), name/level resolution (`tlx-sema`),
   operator/`LET` branch normalization, and variable-read / single-binding checks emit the Lean
   `Model`.
2. **Total semantic leaves vs. TLC evaluation errors:** except in `ChooseSymCertificate.lean` (which
   models `EvalOutcome.error` for empty `CHOOSE`), untouched TLA+ subexpressions are parameterized
   as total Lean functions and predicates (`sem.value`, `sem.test`). Preserving TLC runtime errors
   (such as out-of-domain lookups, incomparable comparisons, or 32-bit overflow in concrete
   expressions) relies on Rust's static domain, totality, and read-scanning gates
   (`phase/domain.rs`, `phase/sym_totality/`).
3. **Mathematical `Nat`/`Int` vs. 32-bit machine overflow (`-optimize` and `tlx optimize`):** clock,
   frontier, and counter reductions (`AgeCertificate`, `OrderedCertificate`, `NestedCertificate`,
   `LiveCertificate`, `ThresholdCounterCertificate`, `PipelineCertificate`) prove correspondence
   over mathematical integers; an unbounded counter that would eventually hit 32-bit overflow in an
   unreduced run may collapse to a finite quotient under `-optimize` (disabled in `-tlc`). When
   every projected threshold counter is statically proved bounded within `i32::MAX`,
   `threshold-counter-projection` reports checked machine arithmetic instead.
4. **Runtime projection and orbit canonicalization:** Lean proves soundness of the formal `project`
   map (including `Quotient (orbits ...)` and rank keys), while Rust executes `VIEW` evaluation,
   structural rank-key construction (`crates/tlx-eval/src/model/ordered.rs`), and minimum-key
   selection across permutations generated from adjacent transpositions (symmetry generators are
   cross-checked against the unreduced graph within `autosym`'s bounded `symcheck` budget, and
   compiled key evaluation is cross-checked against the interpreter under `TLX_PARANOID=1`).
5. **Offline Lean execution:** `tlx check` and `tlx optimize` write the mandatory `.lean` file
   before state exploration or export without invoking a `lean` process at run time; kernel checking
   is run explicitly via `proofs/check_generated.py` and `crates/tlx-cli/tests/optimization_lean.rs`.

## Overlap with execution optimization

[design.md](design.md#21-crate-map-and-dependency-edges) defines the boundary between the semantic
middle-end (`tlx-sema::optimize`) and the execution compiler (`tlx-compile`). The semantic pipeline
is not a general-purpose algebraic, CSE, or loop optimizer; the small rewrites it keeps exist only
to expose or consume transition-system proofs:

| Current mechanism | Overlap and reason for keeping it here |
|---|---|
| `lower.rs` / `phase/normalize.rs`: configured constant substitution, first-order call and `LET` expansion, constant comparison folding | Overlaps `tlx-compile/src/lower/expr.rs` and `tlx-compile/src/lower/typed.rs`. Normalizes configured roots into a closed, pure IR that proof emitters can inspect; it is not an inlining profitability policy. |
| `simplify.rs`: Boolean identities, constant negation, empty/singleton conjunction and disjunction cleanup | Consumes facts exposed by semantic rules so `FALSE` guards become syntactically explicit to subsequent passes in `tlx optimize`. |
| `simplify.rs`: domain-implied comparisons | Folds comparisons determined by natural, proved-singleton, or saturated counter domains across the whole transition system rather than local literal constants. |
| `constant.rs`: inductively constant state | Proves constancy from `Init` and every remaining `Next` action, which per-action backend folding cannot establish. |
| `dead.rs`: removal of `FALSE`-guard actions | Removes whole unreachable actions from the export transition IR, potentially exposing further inductive constants before counter saturation selects thresholds. |

For example, proving `fixed = 7` inductively turns `fixed /= 7` into `FALSE`, which collapses an
enclosing action guard and lets `dead.rs` drop that action before `counter.rs` computes saturation
caps. Waiting until per-action C or JIT compilation would miss that semantic fixed point and would
not benefit interpreter runs or exported models.

In `verify_cleanup.rs`, independent checkers validate each transformation without calling the pass's
candidate-generation logic. Keep effect/error behavior, integer overflow semantics, and enumeration
obligations separate across these IRs: semantic verification predicates inhabit a closed, pure
fragment, whereas general execution IR expressions do not. Further generic rewrites belong in
`tlx-sema` only when a concrete state reduction requires them; otherwise extend `tlx-compile`.

## Deriving reductions from compiler analysis and mathematics

Each checking reduction pairs a conservative static analysis over HIR — such as monotone backward
liveness `Live = Roots \cup Dependencies(Live)` ([LLVM dataflow](https://clang.llvm.org/docs/DataFlowAnalysisIntro.html))
or forward structural domain inference ([abstract interpretation](https://www.di.ens.fr/~cousot/COUSOTpapers/POPL77.shtml)) —
with a per-model equivalence proof. A state map `P` defines an exact safety quotient when reachable
states satisfy:

- **Observation agreement:** every checked invariant agrees whenever `P(s) = P(t)`.
- **Successor correspondence:** `{P(u) : Next(s, u)} = {P(v) : Next(t, v)}`, lifted from every
  concrete representative `s, t` in the same class, together with coverage of initial states.

Fewer reachable equivalence classes, rather than simpler expressions, deliver the reduction. (An
overapproximation has a different contract: it can admit spurious violations and would require
concrete counterexample validation and refinement.) Reachable domains must be derived inductively
from `Init` and `Next`; checked invariants are observations to preserve, never assumptions that can
justify a reduction. If no guard, transition, or invariant distinguishes numeric values at or above
`10`, `{0}, ..., {9}, {10, 11, ...}` is observationally sufficient, whereas observing `N > 10`
requires keeping `10` distinct from `{11, 12, ...}`.

The same observational criterion extends to structured values, where any candidate partition must
respect definedness, cardinality, key lookups, and evaluation errors:

| Value | Candidate partition | Obligations |
|---|---|---|
| Sequence or tuple | Partition elements or project to length | Preserve observed indices, order, and length; reads, writes, and `Len` must commute with the projection (`LengthCertificate.lean` certifies content-oblivious length projection). |
| Map or record | Mask dead fields or permute symmetric keys | Preserve observed keys, domains, and definedness; backward phase liveness must propagate across phase transitions (`FieldCertificate.lean` certifies phase-masked fields from the configured source without user `VIEW` edits; `EquivSymCertificate.lean` certifies key-permuted maps and records). |
| Set | Map elements to classes | Membership, equality, removal, and `Cardinality` must respect classes; collapsing `{11, 20}` to `{Above10}` is unsound whenever cardinality or exact element removal is observed. |

General numeric interval synthesis and arbitrary element-partition refinement inside live
collections remain future design directions rather than enabled passes. Source inspection of
external unbounded specifications also highlights structural limits where standalone local
projections are insufficient:

| Pattern | External motivation | Certified coverage and remaining limits |
|---|---|---|
| Capped relative ages + history | Pragmatic Formal Modeling's `storage-cleaner-improved` stores creation times, advances `time`, tests `created + 2 <= time`, and logs `operations`. | Certified by `AgeCertificate.lean` and `AgeHistoryCertificate.lean`, including dynamic-bound age filters and quotient-observable `Decision` trees. |
| Parameterized history witness tables | Business-logic subscription and billing specifications query whether a specific user has a prior trial or subscription event. | Prefix monitors currently reject free state and local parameters; those models also observe exact event counts, month numbers, and billing indices. |
| Arbitrary ticket allocation and lag | Bakery/Boulangerie mutual exclusion (`Nat` choices, `max + 1`) and replicated-log follower catch-up lag. | Rank-only keys (`OrderedCertificate` / `NestedCertificate`) cover monotone frontier allocation, copies, and anchors, not arbitrary `Nat` choices or `max + 1` arithmetic; follower lag determines catch-up step counts and requires simulation/refinement rather than independent counter caps. |

## Inductively derived state and sequential composition

`DerivedStateCertificate.lean` (`TlxOptimization.DerivedStateRule`,
[proofs/derived/README.md](../proofs/derived/README.md)) eliminates redundant state coordinates
that are inductively determined by retained core coordinates across every reachable state:
whole variables `v = f(C)`, keyed maps `v[k] = g(C, k)` (such as `cachedQuorum[n] = IsQuorum(votes[n], cfg[n])`),
and fixed-schema record fields `r.f = f(C)` (such as inductively constant `recorder.nTimeout = 0`).

- **Inductive proof without trusting invariants:** `INVARIANT` formulas and `Init`/`Next`
  assignments may mine candidate equations, including reversing sibling single-key `EXCEPT`
  updates on `Next` branches, but every candidate must be proved inductively across every `Init`
  and `Next` branch. Branches that forget to update a derived coordinate (e.g., a `Restart` action
  leaving `cachedQuorum'[n]` stale) refuse certification.
- **Exact reachable bijection:** `DerivedStateRule.Model.certificate` instantiates
  `PipelineRule.Application` over reachable states (`valid s := s.2 = m.derive s.1`), proving
  `project_reconstruct`, `reconstruct_project_of_valid`, observation agreement, counterexample
  lifting, deadlock preservation, and `ConstrainedCertificate` preservation. Kernel-checked
  (`decide`) dependency and update tables (`initScalarPreserved`, `initMapPreserved`,
  `stepScalarPreserved`, `stepMapPreserved`) reject forged `.stale` updates.
- **Compound-slot standalone gate:** standalone `derived-state-projection` installs only after
  state-merging projections and `tau-confluence` decline, and only when at least one record field
  or state-dependent compound/heap-allocated whole variable (map, record, set, or sequence) is
  eliminated. Unchanged zero-dependency constant whole variables and scalar-only derived slots are
  skipped standalone (and dropped from compositions unless they strictly unlock additional
  downstream `Erasure` or `PhaseField` slots) so they never add pure `VIEW` overhead or replace
  plain `Erasure`/`PhaseField`. Unobserved/dead coordinates are left to `Erasure`.
- **Sequential multi-stage composition (zero pairwise certificate files):**
  `sequential_projection_with_spec_avoiding_keys` (`crates/tlx-sema/src/optimize/phase/compose/`)
  runs `DerivedState -> Erasure -> PhaseField` in sequence, rewriting the residual branches and
  observations after each stage, fuses the active stages into one projected `VIEW` tuple, and
  emits one sequentially composed Lean certificate (`GeneratedSequentialProjection`, or
  `GeneratedSequentialSymmetry` when composed with `OrbitQuotient`) using `TlxOptimization.compose`
  / `composeConstrained` and `PipelineRule.liftReachableCertificate`. When only one stage fires, it
  emits the corresponding standalone certificate (`GeneratedDerivedState`, `GeneratedErasure`, or
  `GeneratedField`).
- **Refusals and TCB:** cyclic dependencies among derived slots, non-total or overflowing
  derived expressions, bare reads of partially derived records, moved symmetry string keys on
  record schemas, and uncertified declared `.cfg` `SYMMETRY` compositions fail closed. In
  `GeneratedSequentialSymmetry` (`crates/tlx-sema/src/optimize/phase/compose/sym.rs`), composing
  `DerivedState` with `FieldSym` requires zero core and keyed-map dependencies (for example
  inductively constant derived slots such as `recorder.nTimeout = 0`), while composing
  `DerivedState` with `EquivRule` without `FieldSym` refuses actor-keyed `EXCEPT` writes
  (`kmapWritesActor`), record-field core dependencies (`CoreCoord::RecordField`), and branches
  whose un-written core or keyed-map frame is not syntactically discharged by
  `EquivRule.formPreservesVar` (such as rebuilt-record identity assignments). HIR
  lowering, totality/algebraic simplification checks, leaf interpretation, and runtime `VIEW` /
  orbit canonicalization remain in the TCB.

<a id="certified-keyed-symmetry"></a>
## Certified automatic symmetry

Default-mode automatic symmetry (`crates/tlx-cli/src/autosym.rs`) certifies a **disjoint product of
one or more full permutation groups** (`GroupPerm sizes` acting on the tagged disjoint union
`Key sizes := \Sigma g, Fin (sizes g)`), where each factor permutes 2 to 7 model values, opaque
strings, or sort-separated position-typed `Int` scalarset keys of one compatibility class (with
opaque string keys strictly disjoint from unmoved string literals and record field names, and `Int`
keys only at positions a certified scalarset layout marks), and the product order is at most 5,040
(`AUTOSYM_MAX_ORDER`). When the scalarset analysis deduces constant-stabilizing subgroups from the
colored constant hypergraph, `autosym` first tries the bounded `SubgroupSymCertificate`
(`SUBGROUP_MAX_ORDER = 720`, `SUBGROUP_MAX_UNIVERSE = 24`); otherwise it screens candidate sets and
`phase::symmetry_certificate_with_typed_groups` attempts the unified equivariant emitter
(`EquivSymCertificate.lean`), falling back to `ChooseSymCertificate.lean` /
`KeyedChooseEquivCertificate.lean` when `CHOOSE` is used. The internal proof-stage rule name for a
standalone symmetry stage is `keyed-symmetry` (recorded in generated Lean and any non-zero
`<idx>_<rule>.lean` stage filename), while the `Optimizations:` banner and `-stats json`
`optimizations` entries report the stage name as `symmetry`. See [proofs/symmetry/README.md](../proofs/symmetry/README.md) for
reproduction commands.

### Scope

- **`EquivSymCertificate.lean` (`phase/equiv_sym/`):** unified equivariant value and keyed-state
  symmetry emitter handling fixed/mixed maps, scalar/optional key slots, sets of keys, key-valued
  maps `[K1 -> K2]`, nested maps, single- and multi-key message records, bounded sequences or tuples
  of keys, general finite sets, set comprehensions, `KSubset`, `IsInjective`,
  sort-separated position-typed `Int` scalarsets, standard `Bags` multisets `EmptyBag`/`SetToBag`/`BagToSet`/`IsABag`/`BagIn`/`CopiesIn`/`(+)`/`(-)`/`BagUnion`/`\sqsubseteq`/`BagCardinality`/`BagOfAll`
  (and pure `BagsExt` definitions `BagAdd`/`BagRemove`/`BagRemoveAll`/`SumBag`/`ProductBag`),
  commutative-associative finite folds `FoldSet`/`FoldFunction`/`FoldFunctionOnSet`/`MapThenFoldSet`/`FoldBag`
  and recursive `CHOOSE` `+`/`*`/`\cup`/`\cap` folds over `+`, `*`, `\cup`, `\cap`, `/\`, `\/`, or
  index-ordered sequence folds `FoldSeq`/`FoldLeft`/`FoldRight`/`FoldLeftDomain`/`FoldRightDomain`
  when no non-fold `CHOOSE` over keys is present. Non-bag/overflowing multiset operations and
  non-CA/overflowing/out-of-domain folds fail closed.
- **`ChooseSymCertificate.lean` (`phase/choose_sym/`):** certifies `CHOOSE`-bearing models whose
  selections are (1) unique-witness key choices (`x = target`, `ChooseOne`, or inductively proved
  at-most-one active key in a key set or Boolean flag map), (2) projected uniform/constant-value
  choices (key-free-value record comprehensions, predicate-pinned `.val`, or inductively proved
  uniform-value message sets), or (3) commutative-associative recursive `CHOOSE` integer set-sum
  folds (`chooseFoldAdd`), while preserving empty-witness `CHOOSE` errors (`EvalOutcome.error`).
- **`SubgroupSymCertificate.lean` (`phase/equiv_sym/`):** constant-stabilizing permutation subgroups
  (order `<= 720`, universe `<= 24` moved `ModelValue`, opaque `String`, and position-typed `Int`
  atoms) deduced from the
  colored constant hypergraph `Aut(C)`, including coupled multi-sort mappings (such as
  `(c1 c2)(k1 k2)` fixing `c1 :> k1 @@ c2 :> k2`) and cyclic/dihedral ring automorphisms (`Z_N`,
  `D_N`, including integer rings). Every read constant structure is lifted into Lean `ConstVal`, and the runtime generator
  list is decidably verified (`generatorsValid consts generators = true`), so Lean rejects
  permutations that violate coupled or ring constants.

### Lowered Rule & Lean Certificate

- **`EquivSymCertificate.lean`** lowers normalized `Init`, `Next`, and `INVARIANT` formulas into a
  closed recursive finite value and formula IR (`Val`, `Expr`, `SetPred`, `Form`), proves
  equivariance under `GroupPerm`, and constructs the permutation-quotient certificate (verifying
  `Init` equivariance directly in Lean). Six theorem audits verify the certificate, safety with and
  without stuttering, counterexample lifting, deadlock preservation, and formal orbit-key equality.
- **`ChooseSymCertificate.lean`** pairs an inductive reachability invariant (`InvPlan` for
  at-most-one active flags and uniform message payloads) with outcome-preserving `CHOOSE`
  equivariance lemmas over the reachable sub-transition system before lifting to the unrestricted
  safety, counterexample, deadlock, and orbit-key theorems.
- **`SubgroupSymCertificate.lean`** lowers the read constant structures to `ConstVal`, proves the
  candidate generators preserve them (`generatorsValid`), and discharges the same quotient
  obligations for the subgroup's orbit canonicalization.
- **`TemporalSymCertificate.lean`** extends `OrbitQuotient.lean` with equivariant temporal state
  atoms, action atoms, and weak/strong fairness obligations (`WF`/`SF`), proving fair-trace
  projection/lifting, LTL verdict equivalence (`temporal_optimization_correct`), and finite-orbit
  concrete lasso unrolling (`quotient_lasso_lifts`, `orbit_finite`) for both full-product
  (`GeneratedTemporalSymmetry`) and subgroup (`GeneratedTemporalSubgroupSymmetry`) reductions.

### Refusals & Trusted Computing Base (TCB)

- **Refusals:** overlapping or unused groups in a requested product, partial/pinned subgroups,
  product order above 5,040 (`AUTOSYM_MAX_ORDER`) or a constant-hypergraph subgroup above 720
  elements or 24 moved atoms (`SUBGROUP_MAX_ORDER` / `SUBGROUP_MAX_UNIVERSE`), unproved `CHOOSE`
  dependencies, primed non-core reads where unsupported, incomparable slot payloads, non-equivariant or uncertified
  temporal properties/fairness (such as per-atom `WF`/`SF` or omitting `VIEW`s under liveness), a declared
  verbatim `SYMMETRY`, a user `VIEW` that is not a duplicate-free tuple of state variables
  (computed or repeated expressions), uncertified constraint or action/init-property shapes (the
  state `CONSTRAINT`, implied-init `PROPERTY` conjuncts, `ACTION_CONSTRAINT` and `[][A]_v`
  action-property conjuncts are covered when `ConstrainedCertificate` lowers them and the checks
  factor through the retained representative), aliases, and state-dependent effects. Even forced
  candidates (`TLX_AUTOSYM_FORCE`) require a connected certificate. When a product subset fails
  certification within `autosym`'s search budget, `autosym` falls back to the largest-order
  certifiable disjoint product or singleton subgroup.
- **TCB:** parsing and HIR normalization (`SymNormalizer`), forward structural domain inference and
  shape bijection (`phase/domain.rs`), the shared `phase/sym_totality/` gate (which proves totality,
  TLC comparability including typed vs. untyped model values, 32-bit checked-arithmetic bounds, and
  finite enumerability strictly from `Init` and `Next` without assuming invariants), runtime
  permutation closure from adjacent transpositions,
  and runtime minimum-key orbit canonicalization (the Lean orbit theorem characterizes the formal
  quotient, not the Rust minimum-selection procedure).

## Unobserved state projection

Unobserved-state erasure (`phase/erasure/`) computes a backward cone of influence
over whole state variables and inductively fixed-schema nested record leaves,
omitting coordinates that cannot affect any guard, retained state update, or
checked observation (such as action-label variables in CCF's `Consistency.tla`
or nested telemetry/trace leaves inside fixed-schema state records). This rule
is purely structural and never inspects variable, field, action, or module names:

```tla
Init == x = 0 /\ tag = "init"
Next == (x' = 1 - x /\ tag' = "flip")
     \/ (UNCHANGED x /\ tag' = "idle")
Inv == x \in {0, 1}
```

Five reachable concrete states collapse to two projected classes over `<<x>>`, while stored
representatives retain their real `tag` values for trace replay. The same projection
generalizes to nested fixed-schema records such as `rec = [cfg |-> [live |-> 0, trace |-> "init"], note |-> 0]`,
retaining `[cfg |-> [live |-> rec.cfg.live]]` in the visited-state key while keeping full
concrete records in stored representatives and counterexample traces.

### Scope

1. **Inductive nested fixed-schema records (`phase/erasure/record_fields/`):** greatest-fixed-point
   discovery infers a prefix-tree `RecordSchema` up to depth `MAX_RECORD_DEPTH = 8` and
   `MAX_SCHEMA_FIELDS = 64` total leaves across all `Init` and `Next` branches, supporting
   record literals, `:>`, `@@`, multi-step `EXCEPT` (`!.a.b`), nested `@`, `IF`, total
   `CASE ... [] OTHER`, `LET` and helper operators, dot and string indexing (`r.a.b` /
   `r["a"]["b"]`), `DOMAIN` at any schema path (`DOMAIN r.a`), sibling sub-record swaps,
   and cross-variable fixed-record copies. If an inner sub-record changes shape on a branch
   or collides with a moved `String` symmetry key, GFP coarsens only that sub-record to an
   opaque leaf while preserving fixed outer siblings. Temporal erasure
   (`ErasedTemporalCertificate.lean`) stays capped at depth-1 record fields, and Stage 1
   `DerivedState` stays at depth-1 record fields while feeding its narrowed branches into
   Stage 2 nested `Erasure`.
2. **Proved-total pure deterministic initializations and updates:** omitted variables and
   dead record leaves may initialize to and be updated by arbitrary pure, unprimed
   deterministic expressions over structured TLA+ values (scalars, records, functions, sets,
   sequences/tuples, conditionals, finite quantifiers, `EXCEPT`, copies including dead copy
   cycles, and `UNCHANGED`), plus retained primed coordinates for intra-step scratch
   assignments, provided the shared `phase/sym_totality/` gate proves every initialization,
   branch update, shadowed overwritten RHS (`@@` / `EXCEPT`), and conditional selector
   guard (`IF` / `CASE`) total, error-free, and 32-bit overflow-free strictly from `Init`,
   `Next`, and preceding left-to-right branch guards/bindings (never assuming checked
   invariants).
3. **Iterative pruning of uncertifiable cones:** if a dead variable or dead record leaf's
   initialization, update, or shadowed/conditional term fails totality or single-binding
   verification, that coordinate and every coordinate it transitively reads are promoted
   back to live and remaining independent unobserved coordinates are re-checked, so one
   partial or unbounded auxiliary leaf never blocks erasing independent ghost state.
4. **Single-binding discipline:** conjunction sums binding counts per variable while disjunction,
   `IF`, and `CASE` take the maximum, requiring at most one binding on every syntactic alternative.
   This rules out implicit equality guards such as `UNCHANGED tag /\ tag' = "idle"` that test old
   values without reading them syntactically.
5. **Closed live cone (`peel_projection_spine`):** checks, guards, effects, quantifier bounds,
   and retained updates seed and close liveness backward across resolved calls, `LET` helpers,
   and conservatively scanned higher-order operator actuals. Reading an enclosing record or
   sub-record (`rec`, `rec.cfg`), indexing dynamically (`rec.cfg[k]`), or passing a sub-record
   to an opaque `RECURSIVE` helper marks that entire subtree live. Primed occurrences outside
   recognized assignments count as reads.

### Lowered Rule & Lean Certificate

`phase/erasure/emit.rs` lowers whole-variable and nested fixed-schema record-leaf erasure into
`ErasureRule.RecordModel` in `ErasureCertificate.lean`, representing each partially erased
record's retention prefix tree as an inductive `RecordSchema` and concrete/projected nested
record values as `RVal V`. Kernel-decided (`decide`) tables bind every live and dead leaf path
bijectively (`schema_well_formed`, `live_origin_valid`, `live_slot_complete`,
`slot_origin_valid`, `whole_slot_valid`, `dead_slot_complete`), while `RecordModel` proves:

- inductive schema conformance on all reachable concrete states (`schema_invariant`),
- path projection and reconstruction identities (`project_reconstruct`,
  `reconstruct_project_valid`, `extract_reconstruct`),
- exact live-sibling observation equivalence (`live_sibling_reads_original`, load-bearing
  inside `certificate`),
- `DOMAIN` stability at every schema path (`domain_preserved`),
- shadowed-term definedness derived from kernel-checked `(branch, guardId, termId)` obligation
  tables (`init_shadowed_ok`, `step_shadowed_ok`, `shadowed_init_defined`,
  `shadowed_step_defined`), and
- safety, raw-concrete safety (`raw_optimization_correct`), stuttering safety, counterexample
  lifting, deadlock preservation, and symmetry equivariance (`project_equivariant`,
  `reduced_automorphism_of_concrete`).

When automatic symmetry is also active, `phase/equiv_sym/` (`ErasedEquivCertificate.lean`)
composes nested fixed-record erasure with symmetry over the exact narrowed `VIEW` — binding each
partial record variable (`partialVar`/`partialOfVar`) to its inductive `RecordSchema` and
path-bijection tables, kernel-checking that every lowered `EquivRule` init/step branch conforms
to `(partialSchema r).projected` (`init_matches_schema`, `step_matches_schema`), proving
`schema_invariant`, `project_reconstruct`, `reconstruct_project_valid`, `extract_reconstruct`,
`live_sibling_reads_original`, `domain_preserved`, and `shadowed_init_defined` /
`shadowed_step_defined`, and narrowing nested `ScalarsetLayout::Record` trees for position-typed
`Int` scalarsets in both `tlx-sema` and `tlx-eval`. In sequential multi-stage composition
(`phase/compose/`), `DerivedState -> Erasure` (`GeneratedSequentialProjection`) likewise
instantiates `ErasureRule.RecordModel` directly, while flat downstream bridges
(`Erasure -> PhaseField`, `DerivedState -> Erasure -> PhaseField`, `FieldSym`, and
`DerivedState -> Erasure -> EquivSym`) decline partial record splits so no composed certificate
skips the checked record split.

### Refusals & Trusted Computing Base (TCB)

- **Refusals:** enclosing record/sub-record reads, dynamic or out-of-schema selectors, escaping
  sub-records passed to opaque recursive operators, partial/overflowing/empty-domain/multi-binding
  hidden updates or shadowed/conditional terms, observable builtin effects, unresolved operator
  constants, record schema depth `> 8` or leaf counts `> 64` (coarsened/declined; decomposition
  depth `>= 64`), temporal specs needing depth `>= 2` record erasure, erasure normalization above
  its 400,000 work budget or depth `>= 128`, branch splitting above 100,000 nodes or depth
  `>= 128`, read-scan recursion depth `>= 192` (with projection chains above 63 steps treated as
  enclosing reads), intra-step scratch substitution above 16,384 nodes or depth `>= 96`, and
  observations outside invariants/deadlock/supported constraints and action properties.
- **TCB:** HIR schema discovery, dependency and single-binding analysis, branch normalization,
  `sym_totality` totality/overflow verification, universal leaf interpretation of retained HIR,
  and runtime `VIEW` fingerprinting.

## Finite history projection

`phase/history.rs` summarizes append-only event sequences whose concrete length is unbounded (as in
the `operations` log of the external `pragmatic/database-blob` specifications when bounded
step-count constraints are removed; see [proofs/history/README.md](../proofs/history/README.md) and
[proofs/blob/README.md](../proofs/blob/README.md)).

### Scope

- One append-only sequence variable whose element domain is proved finite from `Init` and `Next`,
  initialized to a finite tuple and bound once per branch via `Append`, self-copy, finite tuple
  reset, or `IF` combinations thereof (scanning appended values and conditions so evaluation errors
  remain observable).
- Observations and feedback predicates built from emptiness, proved structural membership
  (`history \in Seq(Op)`), and universal or existential prefix monitors over `1..Len(history)` and
  `1..i` using total scalar equality/inequality and Boolean connectives:

```tla
\A i \in 1..Len(history):
    history[i].kind = "WRITE" \/
    \E j \in 1..i:
        history[j].kind = "WRITE" /\ history[j].value = history[i].value
```

  Existential monitors (such as `\E i \in 1..Len(history): history[i] = "READ" /\ \A j \in 1..i:
  history[j] # "WRITE"`) are also supported.
- **Summary feedback (`phase/history/lean/feedback.rs`):** supported history predicates may feed
  into branch guards, retained-state updates, appended event values, and conditional append/reset
  tests, provided branch quantifier bounds and `Init` remain history-independent.

### Lowered Rule & Lean Certificate

For history `h`, let `S(h)` be its seen element set and `P(h)` a universal prefix monitor. Appending
`x` leaves earlier prefix obligations intact and adds an obligation depending only on `x` and
`S(h) \cup {x}` (because numeric indices and multiplicities are unobserved), so `S(h)` and `P(h)`
determine `S(Append(h, x))` and `P(Append(h, x))`. Retaining `P(h)` alongside `S(h)` is essential:
`<<"WRITE", "READ">>` and `<<"READ", "WRITE">>` have equal element sets, and re-evaluating old
events against the final seen set would be unsound under negation. Existential monitors follow the
dual recurrence `E(Append(h, x)) = E(h) \/ Q(x, S(h) \cup {x})` and store `~(\E i : Q(i)) = (\A i :
~Q(i))` so both quantifiers share one conjunction fold. Over an alphabet of size `A` and `k`
monitors, the summary has at most `2^(A + k)` values regardless of concrete history length.

`phase/history/lean.rs` emits initial seeds, append/copy/reset transfers, prefix predicates, and
explicit Boolean feedback holes (recorded with exact HIR mappings so consumers receive summary bits
rather than raw `history`) into `HistoryCertificate.lean`, which proves concrete indexed-prefix
evaluation equals the reduced summary and discharges initialization, successor correspondence from
every representative, invariant preservation, counterexample lifting, and deadlock preservation.

### Refusals & Trusted Computing Base (TCB)

- **Refusals:** raw `Len(history)` observations, `Head` / `Tail` / arbitrary numeric indexing,
  future-looking bounds (`j \in i..Len(h)`), free state or local parameters inside prefix monitors,
  dependent branch binders, next-state history reads, heterogeneous comparisons, duplicate bindings,
  and symmetry composition.
- **TCB:** HIR normalization, forward finite-alphabet and structural field/comparison totality
  inference, Boolean hole substitution in consumer HIR leaves, and runtime `VIEW` evaluation.

## Relative-age projection

`phase/age.rs` caps unbounded logical-clock ages in fixed-domain record maps and optionally composes
that reduction with a finite history summary. On Pragmatic Formal Modeling's
`storage-cleaner-improved/storagecleanerimproved.tla`, singleton `TypeOk` completes without a
transition budget in 820 distinct / 3,083 generated states, while selecting `ConsistentReads`
produces its genuine concrete counterexample (completed A/B runtime comparisons against the
unreduced model still require a bounded configuration; see
[proofs/age/README.md](../proofs/age/README.md)).

### Scope

- **Clock and timestamp maps (`phase/age/lean.rs`):** one logical clock initialized to `0` and
  updated by `+ 1` or `UNCHANGED`, paired with fixed-domain maps (at most 256 slots) of records
  carrying one timestamp field initialized to `0`, reset to the current clock on non-ticking steps,
  kept, or erased to a timestamp-free sentinel literal (establishing `0 <= timestamp <= clock` from
  transfers alone). Whole-record equality is allowed only against literals lacking the timestamp
  field so stamped and unstamped domains stay disjoint. Comparisons `timestamp + delay` against
  `clock` (`0 <= delay <= 1,000,000`) determine each map's cutoff (e.g. `timestamp + 2 <= clock`
  keeps unstamped, `0`, `1`, and `2+`; strict or exact tests add one class when required).
- **Finite and dynamic-bound filters and quantifiers (`phase/age/lean/filters.rs`):** set filters
  `{k \in D : P(k)}` (up to 256 positions per consumer) and single or nested universal/existential
  quantifiers over constant sets or **dynamic domains enumerated from inferred finite upper bounds**
  (emitted with explicit membership tests: implication for `\A`, conjunction for `\E` and filters,
  preserving empty domains and nested binder scopes). Consumers receive exact selected sets for
  retained assignments, record updates, set unions, and invariants.
- **Single-history composition and quotient-observable decisions (`phase/age/lean/history.rs`,
  `phase/age/lean/decisions.rs`):** composes one relative-age clock with one finite history over a
  shared retained core. Quotient-observable age deadlines and history-summary predicates may drive
  history-dependent timestamp choices, age-dependent history event values and transfer conditions,
  dependent retained payload updates, and mixed age/history filter consumers.

### Lowered Rule & Lean Certificate

- **Standalone age (`AgeCertificate.lean`):** models timestamps as `Option Nat` bounded by `clock`,
  projects them to presence plus `min (clock - timestamp) cap`, and proves tick/reset/erase
  transfers and all strict/non-strict deadline comparisons commute with capping.
- **Filters and Boolean bindings:** `Test.select` passes exact selected source positions to consumer
  set placeholders, and `Test.bind` passes exact history-summary Booleans alongside selected sets
  with separate ordered argument mappings; concrete/reduced selection and binding lemmas connect
  those placeholders to the source predicates without exposing raw `clock`, uncapped age magnitudes,
  or raw history sequences to semantic leaves.
- **Decisions and combined model (`AgeHistoryCertificate.lean`):** lifts quotient-observable
  conditions and nested event/payload builders into `Decision` trees with proved concrete/reduced
  evaluation equality and continuation lemmas, then proves product initialization, successor lifting
  from every representative, invariant preservation, counterexample lifting, and deadlock
  preservation in `GeneratedAgeHistory` by reusing proved age and history transfer lemmas rather
  than assuming standalone preservation premises.
- Mathematical natural-number clock semantics may eliminate eventual 32-bit overflow of `clock + 1`
  or `timestamp + delay`; concrete runtime arithmetic remains checked.

### Refusals & Trusted Computing Base (TCB)

- **Refusals:** clock decrements or increments other than `1`, future timestamps, post-`Init` resets
  to a fixed constant timestamp, timestamp-to-timestamp or raw absolute-time observations,
  **next-state (primed) reads** of age-map fields, domains, or age-filtered sets (leaves receive old
  timestamp presence only), **unenumerable dependent binders** lacking an inferred finite upper
  bound, **multiple histories**, symmetry composition, and slot/filter/generation budget exhaustion.
  When combined age/history certification declines, `project_state` falls back to standalone
  `AgeCertificate.lean` or `HistoryCertificate.lean` when available.
- **TCB:** HIR branch normalization, forward domain and finite-upper-bound inference (tracking
  distinct record shapes and never assuming invariants), partial-read totality, placeholder/leaf
  interpretation, and runtime `VIEW` evaluation.

## Ordered allocation and live versions

`phase/ordered.rs` and `phase/ordered/` collapse unbounded monotonically allocated identifiers to
their relative order or anchor phase, with dedicated runtime projection in
`crates/tlx-eval/src/model/ordered.rs`. See [proofs/ordered/README.md](../proofs/ordered/README.md).

### Scope

Three connected emitters cover progressively richer allocation shapes:

1. **Scalar frontier (`phase/ordered/lean.rs`):** one frontier variable initialized to a positive
   literal and retained or incremented by nonnegative literals, with no copies in other state
   variables. Observations may compare the frontier against literals `<= initialValue`, test `Nat` /
   `Int` membership, or compare `Cardinality({frontier, initialValue})` against a literal.
2. **Nested families (`phase/ordered/nested/`):** multiple independent frontier families and copied
   identifiers stored at fixed paths inside records, tuples, and finite-domain maps (completing
   [proofs/ordered/Nested.tla](../proofs/ordered/Nested.tla) in 13 states). Initialization bounds
   every numeric occurrence by its family's frontier; branches may copy live identifiers, write
   retained nonpositive/anchor literals, branch on inter-identifier or anchor comparisons, or
   allocate fresh offsets within a branch's frontier increment across expanded finite actor bounds.
3. **Immutable live version table (`phase/ordered/nested/live.rs`):** adds one append-only version
   table initialized at the singleton initial frontier and extended by one entry when the frontier
   increments by `1` (completing
   [proofs/ordered/LiveVersions.tla](../proofs/ordered/LiveVersions.tla) in 89 states). Payloads are
   identifier-free and may be read in guards, retained updates, conditional identifier transfers,
   and new payload construction exclusively through current live references, allowing obsolete
   table entries to be collected in the quotient key.

### Lowered Rule & Lean Certificate

- **`OrderedCertificate.lean`** lowers branches, state constraints, and retained-core action checks
  into `OrderedRule.Model`, projects the frontier to
  whether `frontier = initialValue` (preserving duplicate-sensitive `Cardinality({frontier,
  initialValue})`), and proves `runtime_key_equivalent` between formal projections and runtime rank
  keys. Proof review of an earlier uncertified analysis exposed a concrete soundness defect: an
  intermediate expression `Cardinality({clock, 1})` dropped numeric provenance of the anchor `1`,
  collapsing `clock = 1` and `clock = 2` despite different future transitions and missing a `bad =
  TRUE` violation at `clock = 3` ([HiddenAnchor.lean](../proofs/ordered/HiddenAnchor.lean) disproves
  any reduced relation for that former key). Anchors are now retained at every colored intermediate
  value, and the regression checks the genuine failure with a connected certificate across all tiers.
- **`NestedCertificate.lean` and `NestedRank.lean`** verify completeness of the generated path and
  anchor reference vector, prove order-pattern quotient correspondence, and prove canonical positive
  ranks plus exact `<= 0` sentinels match that quotient.
- **`LiveCertificate.lean`** replaces `table[ref]` lookups with typed root-payload inputs (never
  passing the raw table to semantic leaves), proves old live reads survive append and fresh reads
  yield the appended payload, and connects the retained ranked-table graph to the quotient key.
  Mathematical integer allocation may eliminate eventual 32-bit frontier overflow.
- **Action checks (`Ordered`/`Nested`/`Live`):** an `ACTION_CONSTRAINT` or `[][A]_sub` action
  `PROPERTY` is lowered only when neither its action nor its stuttering subscript mentions a
  projected allocation, rank pattern, or live-version path. Each such predicate becomes one opaque
  `sem.actionTest` atom over the retained core pair `(s.core, t.core)`, and the certificate proves
  `ConstrainedCertificate` directly: `actionConstraint`/`actionObserve` are evaluated identically on
  both endpoints because the projection preserves the retained core exactly.

### Refusals & Trusted Computing Base (TCB)

- **Refusals:** dynamic container domains or shapes, identifier-valued map keys or sets (which still
  exclude the general MongoDB collection-incarnation model in
  [crates/tlx-cli/tests/fixtures/optimization_ordered/README.md](../crates/tlx-cli/tests/fixtures/optimization_ordered/README.md),
  whose handwritten 19,048-state TLC `VIEW` remains a future target rather than an automatic claim),
  cross-family comparisons, general arithmetic on identifiers, full version-table enumeration,
  arbitrary historical-version lookups, primed table reads, allocation identifiers inside history
  payloads, numeric-dependent payload construction, and symmetry composition. Action constraints and
  action properties that read any projected allocation value, rank comparison, or live-version entry
  (including a `[A]_vars` subscript over a projected variable) are refused.
- **TCB:** HIR normalization, fixed-shape and forward domain inference, independent leaf
  interpretation, and the runtime structural rank-key walker (`ordered.rs`).

## Length-only sequence projection

`phase/sequence.rs` projects one or more top-level sequence variables to their exact `Len(seq)` in
the state key when sequence elements cannot influence guards, successor lengths, or invariants
(motivated by `Examples/specifications/FiniteMonotonic/ReplicatedLog.tla`, where `2^k` concrete
transaction logs of length `k` collapse to one length class per `executed` map, though unbounded
lengths and execution counters still leave the full mathematical graph infinite; see
[proofs/length/README.md](../proofs/length/README.md)).

### Scope

- One or more sequence variables with a proved `Seq(D)` domain from `Init` and `Next`, bound once
  per branch via tuple literals, self-copy, `Append`, or `IF` combinations whose element and
  condition expressions do not read projected sequence contents (preserving observable element
  evaluation errors).
- Remaining reads restricted to `Len(seq)` and structural membership predicates (`seq \in Seq(T)`)
  proved identically true by forward domain inference without hiding type errors. Exact lengths are
  kept, preserving length arithmetic and 32-bit overflow behavior without saturating counters.

### Lowered Rule & Lean Certificate

`phase/sequence/lean.rs` lowers all projected sequences' initial lengths and tuple/copy/append/`IF`
length transfers into `GeneratedLength`. Semantic leaves receive retained variables and current
lengths only. `LengthCertificate.lean` proves transfer commutation and constructs initialization,
successor correspondence from every representative, invariant preservation, counterexample lifting,
and deadlock preservation.

### Refusals & Trusted Computing Base (TCB)

- **Refusals:** `Head`, `Tail`, `SubSeq`, element indexing `seq[i]`, sequence equality, primed
  length reads (`Len(seq')`), duplicate bindings, observable effects, liveness/handwritten-view
  configurations (such as upstream `MCReplicatedLog`), and symmetry composition.
- **TCB:** HIR normalization, forward structural domain/totality inference, semantic leaf
  interpretation, and runtime `VIEW` evaluation.

## Phase-dependent field projection

`phase.rs` derives a finite control phase and backward per-phase liveness `Live[phase, slot]` for
(1) a record variable or fixed-domain map of records, or (2) a scalar phase variable or fixed-domain
phase map governing parallel companion variables over the same domain (such as PlusCal `pc`-governed
process-local maps). Dead non-singleton slots are replaced with per-slot monomorphic sentinels in the
state key while preserving record shapes, map keys, and control values (motivated by `serverStates`
in `pragmatic/database-blob`, client records in BookKeeper's `LedgerChaining`, and PlusCal
`pc`-governed process maps such as `DijkstraMutex` and `ParReach`; see
[proofs/field/README.md](../proofs/field/README.md)).

### Scope

- **Control sources and companion slots:**
  - Record variables or exact fixed-domain maps (up to 256 keys) of records (up to 32 fields) with a
    control field ranging over at most 32 mutually comparable scalar literals or model values and
    initialized to constant phases.
  - Scalar phase variables (`2 <= |Phases| <= 32`) governing eligible non-singleton scalar companion
    variables, or exact fixed-domain phase maps `[K -> Phases]` (`1 <= |K| <= 256`,
    `2 <= |Phases| <= 32`) governing eligible non-singleton parallel companion maps over the exact
    same domain `K`. Companion variables that are singleton-valued, live in every phase, or updated
    outside single-actor alignment remain untouched in the retained core `C`.
- Forward structural domain inference over `Init` and `Next` (tracking integer lower bounds,
  sequence elements, record fields, and function overrides) to verify exact map key sets and
  discharge always-true structural membership invariants (such as `Seq(Nat)` or `[Procs -> Nodes]`).
- Single-binding transfers (up to 512 normalized alternatives with `IF` splitting and 128
  phase-expanded certificate cases): `UNCHANGED` / self-copy, `EXCEPT` field or entry updates
  (including nested `[@ EXCEPT !.f = ...]` and partial nested companion updates that preserve source
  liveness), whole-record literals (`r' = [f1 |-> e1, ...]`), whole-entry map replacements
  (`[m EXCEPT ![actor] = [f1 |-> e1, ...]]`), and uniform `FnConstruct` resets when `|K| = 1`,
  expanding `@` only when prior writes provably cannot alias the updated point. All updates to the
  control and projected companion variables on a branch must agree on at most one actor in `K`.
- **Phase-guarded state observations:** invariants, init properties, and state constraints may guard
  slot reads behind phase tests (`ctrl = P => Q(slot)`, `\A k \in K : ctrl[k] = P => Q(m[k])`,
  `IF ctrl[k] = P THEN ...`, and short-circuiting `/\` / `\/`), recording `observed[p, f]` only in
  phases where the slot is actually evaluated. Unguarded reads and two-state action checks
  conservatively mark `observed[p, f] = true` for all phases `p`.
- **Monomorphic sentinels and profitability:** each projected slot chooses a sentinel from its
  inferred domain (`0`, `FALSE`, `""`, `{}`, `<<>>`, a constant record of sentinels, or an observed
  initial constant) so `EncModel` (`view_shape.rs`) infers a monomorphic compiled `VIEW` without
  widening to `Dyn`. Singleton-valued dead slots are refused so zero-gain masks are never installed.
  When multiple control candidates qualify, selection prefers certified candidates and then the
  candidate with the most projected slots.

### Lowered Rule & Lean Certificate

For each candidate control source, backward dataflow computes `Live[phase, slot]` to a least fixed
point (with fixed-point pruning of all-live or ineligible companion variables back into `C`):

1. Seed liveness from `Next` guards, quantifier bounds positioned after their preceding phase guards,
   update expressions (scanned even for dead targets so evaluation errors are preserved), and
   phase-guarded state predicates (`INVARIANT`, `init_props`, `CONSTRAINT`), restricting reads to a
   phase only after a recognized control guard has been evaluated (keeping by-name operator actuals
   in the callee's control context).
2. Seed liveness from unprimed and primed slot reads in every `ACTION_CONSTRAINT` and `[][A]_sub`
   action `PROPERTY`, retaining each read slot in every phase and marking it observed across all
   phases so the projected endpoint keeps the exact value the check reads.
3. Summarize recognized single-record, whole-record, or single-actor companion writes whose actor
   domain lies inside the fixed map domain.
4. Across every transition from phase `p` to `q`, propagate every slot live in `q` that is not
   overwritten back into `p`; the control phase stays live in every phase.

`phase/liveness/lean.rs` emits the explicit phase, masked-read, write, and phase-indexed observation
tables (`observed : Phase → Field → Bool`) with per-slot sentinels (`missing : Field → V`) into
`GeneratedField`, and `FieldCertificate.lean` discharges `actorLive`, `globalLive`, `frameLive`, and
`observedLive : ∀ p f, observed p f = true → live p f = true` via kernel-checked `decide` (never
assuming liveness preservation) to prove initialization, successor lifting, invariant preservation,
counterexample lifting, and deadlock correspondence. `FieldRule.Model.actionConstraint` and
`actionObserve` take both endpoints' retained cores, phase maps, and observed values, so a certified
endpoint check is evaluated identically on `(s, t)` and on `(project s, project t)` without any
triviality premise.

An action-level slot read keeps its keyed access in the emitted instance: the hole description
records the endpoint, the slot or phase, the source key expression, and the endpoint the key itself
is evaluated in (for example
`data field 1, source key Local(7); primed=false; key primed=false`), exactly as the state-read
emitter records `source key`. Two predicates that differ only in which bound key they read
(`r[i].mode = r[j].mode` versus `r[i].mode = r[i].mode`) therefore remain distinguishable in the
generated certificate even though the projection retains the slot for every key. So do the two
prime scopes: `r'[idx].mode` reads the target map at the source `idx` (`key primed=false`), while
`(r[idx])'.mode` primes the whole lookup and reads the target map at the target `idx`
(`key primed=true`); when a step changes `idx` the predicates disagree, and each read is lowered
against the endpoint it denotes.

### Refusals & Trusted Computing Base (TCB)

- **Refusals:** nonconstant initial phases, primed projected reads in state predicates, cross-actor
  unguarded reads, mismatched actors across control/companion maps on the same branch, whole-record
  or multi-key `FnConstruct` (`|K| > 1`) resets, uncertain `EXCEPT` / `LET` aliasing, duplicate
  writes, singleton-only dead slots, un-overwritten dead-to-live transitions, unknown map domains,
  higher-order or recursive action expansion, effectful actuals (even if unused), budget exhaustion,
  and user-declared `SYMMETRY`. Action checks refuse whole-record/map or primed whole-record/map reads,
  `UNCHANGED`/`ENABLED`/`@` shapes that would observe a managed variable, angle (non-stuttering)
  actions, and `[A]_sub` subscripts that mention the control or any projected companion variable.
- **TCB:** HIR call/`LET` expansion and alias checking, forward structural domain/totality
  inference, leaf interpretation over retained state and recorded slot reads, and runtime `VIEW`
  evaluation.

## Composing projection with symmetry

Two checking projection families are certified to compose with automatic symmetry over one shared
concrete source model via `Rules.lean`'s `compose` and `composeConstrained`:

1. **Unobserved-variable erasure × symmetry (`phase/equiv_sym/` +
   `ErasedEquivCertificate.lean`):** supports
   both single groups and disjoint products of full permutation groups (order `<= 5040`) over the
   exact retained-variable tuple. On the [symmetry composition example](../proofs/symmetry/README.md),
   811 concrete states drop to 27 with erasure alone and 10 with erasure composed with equivariant
   symmetry across all execution tiers, preserving concrete safety violations and deadlocks.
2. **Phase-dependent field masking × equivariant symmetry (`phase/liveness/sym.rs`,
   `phase/liveness/sym/{lower,output}.rs` + `OrbitQuotient.lean` + `FieldSymCertificate.lean`):**
   composes record, map-of-records, scalar companion, or parallel companion-map field projections
   with recursive equivariant symmetry (`EquivSymCertificate.lean`), including constrained checks
   (`CONSTRAINT`, `init_props`, `ACTION_CONSTRAINT`, `[][A]_sub`, and `CONSTANT C <- Def`).
   On unchanged upstream `APParReach.tla` (`Procs = {p1..p5}`), 757,749 field-projected / 93,407
   symmetry-only distinct states drop to 13,919 composed distinct states (6.71x fewer states and
   2.05x faster release wall time than symmetry alone; 9.38x fewer states and 3.76x faster at 6
   processes; see [proofs/field/README.md](../proofs/field/README.md)).
3. **Threshold-counter saturation × equivariant symmetry (`phase/threshold/sym.rs`,
   `phase/threshold/sym/{lower,output}.rs` + `OrbitQuotient.lean` +
   `ThresholdSymCertificate.lean`):** composes in-place threshold-counter saturation (scalar,
   fixed-key, and uniform-cap symmetric `[K -> Nat]` counter maps) with recursive equivariant
   symmetry (`EquivSymCertificate.lean`), including constrained state checks and counter-independent
   action checks (`CONSTRAINT`, `init_props`, `ACTION_CONSTRAINT`, `[][A]_sub`, and
   `CONSTANT C <- Def`). See [proofs/counter/README.md](../proofs/counter/README.md).

### Scope

- **Erasure × symmetry:** `-optimize` selects `unobserved-state-projection`, installing a
  retained-variable tuple `VIEW` in source variable order, and the retained variables plus `Init`,
  `Next`, and checks satisfy `EquivSymCertificate` for a disjoint product of
  full model-value or opaque string groups while omitted variables use certified pure/total updates.
- **Field masking × symmetry (`GeneratedFieldSymmetry`):** `-optimize` selects
  `phase-field-projection` while passing eligible proven symmetry keys
  (`project_state_with_sym_keys`) so dead-field sentinels avoid moved keys and preserve
  `GroupPerm` equivariance. Phases must be key-free atoms, the key domain must be a disjoint union
  of key-free fixed atoms and complete symmetric groups, and all branch guards, witness bounds,
  slot writes, and state/action predicates must lower into the shared `EquivRule` IR over
  `FieldRule.State`. When an eligible `phase-field-projection` does not compose with symmetry
  (for example under `ChooseSymCertificate`), a bounded BFS probe compares both reduced graphs so
  `-optimize` does not displace a stronger certified symmetry.
- **Threshold saturation × symmetry (`GeneratedThresholdSymmetry`):** `-optimize` selects
  `threshold-counter-projection`, each projected counter map's domain partitions cleanly into
  key-free fixed atoms and complete symmetric groups with kernel-checked uniform per-group caps
  (`capUniform : by decide`), and all retained state, counter tests, transfers, initial seeds, and
  state/action checks lower into the shared `ThresholdSymRule` IR. Scoped totality permits
  non-negative constant increments on proven mathematical natural counters while keeping 32-bit
  overflow checks strict on all retained expressions. When an eligible
  `threshold-counter-projection` does not compose with symmetry, the same bounded BFS probe
  compares both reduced graphs so `-optimize` does not displace a stronger certified symmetry.
- **Declared tuple `VIEW`s × symmetry:** in the default mode a user `VIEW` that flattens to a
  duplicate-free tuple of state variables composes with the certified automatic group. Zero-arity
  variable-group definitions expand recursively (`serverVars == <<pc, log>>`,
  `View == <<serverVars, logVars>>`), with `.cfg` definition redirects followed and a group
  assigned a `.cfg` value refused. A
  full-retention tuple is a bijection on states, so the plain
  `EquivSymCertificate` / `ChooseSymCertificate` orbit quotient covers it and the runtime keeps
  TLC's `VIEW`-of-the-least-orbit-state fingerprint. A tuple that omits variables passes the exact
  retained tuple to `symmetry_projection_certificate_with_spec`, whose shared erasure walkers reject
  any omitted variable read by a retained guard, update, bound, or check; the accepted composition
  then keys the fingerprint by the orbit of the projected value (the certificate's key). A
  computed or duplicated view, an unparseable nested expression, and a view under a declared
  verbatim `SYMMETRY` fail closed and leave the user's `VIEW` search untouched.

### Lowered Rule & Lean Certificate

`symmetry_projection_certificate_with_spec` matches the exact installed `VIEW` expression (rejecting
any sentinel or structure mismatch) and constructs one unified concrete source model whose
intermediate system is the exact projected image of the source model:

- **`ErasedEquivCertificate.lean`:** proves the erasure certificate
  from every hidden representative and composes it with the orbit quotient on that exact
  intermediate model.
- **`FieldSymCertificate.lean` + `OrbitQuotient.lean`:** embeds `FieldRule.Model` inside
  `FieldSymRule.Model` (with `V = EquivRule.Val`), discharges `actorLive`, `globalLive`,
  `frameLive`, and `observedLive` via kernel-checked `decide`, proves equivariance of
  `FieldRule.mask` (because every dead-field sentinel is a closed key-free `EquivRule.Expr d Empty`),
  and constructs the `EquivRule.OrbitQuotient` on the exact `FieldRule.reduced` /
  `constrainedReduced` intermediate system, composing both stages via `TlxOptimization.compose` and
  `TlxOptimization.composeConstrained`.
- **`ThresholdSymCertificate.lean` + `OrbitQuotient.lean`:** embeds `ThresholdCounterRule.Model`
  inside `ThresholdSymRule.Model` (with `Core = EquivRule.State CoreVar sizes A`), discharges
  `slotBounds`, `slotClosed`, `capUniform`, `templateUniform`, and `SymTest`/`SymTransfer` validity
  via kernel-checked `decide`, proves `saturate_rename`, `evalSymTest_equivariant`, and
  `evalSymTransfer_reduced_equivariant`, and constructs the `EquivRule.OrbitQuotient` on the exact
  `ThresholdCounterRule.reduced` / `constrainedReduced` intermediate system, composing both stages
  via `TlxOptimization.compose` and `TlxOptimization.composeConstrained`.

Two independently generated certificates for unrelated models cannot authorize application. At run
time, `tlx` projects first and canonicalizes the projected value under the total structural order
(`InterpModel::projected_orbit`), so forgotten fields, forgotten variables, or counter magnitudes
above their caps cannot split or bias orbits. A certified declared tuple `VIEW` that omits
variables uses the same projected-orbit key over the exact retained tuple. Theorem audits cover the intermediate stage
certificate (`erasure_certificate`, `field_certificate`, or `threshold_certificate`), the
orbit-quotient `symmetry_certificate`, the composed `certificate`, safety with and without
stuttering, counterexample lifting, deadlocks, formal `orbit_key_equivalent`, and (when constrained)
all constrained and constant-substitution theorems.

### Refusals & Trusted Computing Base (TCB)

- **Refusals:** projection families without a composed certificate (age, history, sequence-length,
  and ordered-allocation projections), `ChooseSymCertificate` composition (falls back via bounded
  probe for `phase-field-projection` and `threshold-counter-projection`), non-equivariant sentinels,
  asymmetric per-key counter caps, overlapping `EXCEPT` `@` updates, unsupported
  hidden/field/counter transfers, a declared verbatim `SYMMETRY`, and computed or guard-live user
  `VIEW`s (a certified duplicate-free tuple `VIEW` is the supported exception). Passing
  `-noautosymmetry` retains standalone `ErasureCertificate.lean`, `FieldCertificate.lean`, or
  `ThresholdCounterCertificate.lean`.
- **TCB:** union of the constituent projection and symmetry TCB boundaries, plus runtime projection
  prior to orbit canonicalization.

## Checking boundary

Certified checking reductions apply to exhaustive BFS safety runs without `-simulate`, `-generate`,
`-checksymmetry`, `-coverage`, or `-checkpoint`/`-recover`. State dumps (`-dump`) write concrete
representatives with a reduced-search header; `-dumpTrace` counterexamples are genuine concrete
behaviors. Reduced statistics and remarks name the active rule and omitted variables or projected
fields. Both `InterpModel` and `EncModel` share the projection and replay contract (`EncModel`
infers result shapes for anonymous structural `VIEW` expressions from the current state layout,
rebuilds them on layout widening, and falls back to interpreted key evaluation for unknown shapes).
Measure the complete check: fewer explored states can still cost more wall time when projection or
orbit canonicalization overhead dominates.

## Threshold-counter projection

`threshold-counter-projection` (`crates/tlx-sema/src/optimize/phase/threshold/`) saturates one or
more monotone/resettable natural-number counters in place via an internal `VIEW` while leaving
arbitrary retained TLA+ state `C`, concrete transitions, deadlock checks, and un-capped concrete
counterexample traces intact. See [proofs/counter/README.md](../proofs/counter/README.md).

### Scope

- **Projected counters:** scalar variables with inferred non-negative integer domain (`>= 0`) and
  fixed-domain per-actor counter maps `[Actor -> Nat]` (`1 <= |Actor| <= 64`, mutually comparable
  keys, total projected slots `<= 256`), alongside arbitrary retained state variables `C`.
- **Initializations and transfers:** every `Init` branch binds each projected counter once to a
  non-negative constant natural (or counter-free `IF` over constants, or fixed-domain map
  constructor over constants). Every `Next` branch binds each projected counter once via `keep`
  (`c` / `UNCHANGED`), `reset(r)` (`0 <= r <= i32::MAX`), `add(d)` (`c + d` or `d + c`,
  `0 <= d <= i32::MAX`), fixed-domain map constructors / single-index `EXCEPT` updates whose index
  is counter-free and proved in `DOMAIN c`, or conditional `IF` trees over threshold-safe
  conditions.
- **Allowed reads:** threshold comparisons against constant integer literals (`<`, `<=`, `=`, `/=`,
  `>`, `>=`) in guards, `IF` conditions (including retained equations `x' = IF c < T THEN a ELSE b`),
  invariants, init properties, and state constraints, plus domain memberships (`Nat`, `Int`,
  `lo..hi`, finite integer sets, `[D -> R]`), `DOMAIN m` for map counters, and finite quantifiers
  over exact sets. Pure counter-free recursive helpers (such as `sumList` over retained tuples) and
  `INSTANCE` variable substitutions are permitted in retained expressions.
- **Cap selection and profitability:** for each counter, `cap` is the maximum required threshold
  (`T` for `< T` and `>= T`; `T + 1` for `<= T`, `> T`, `= T`, `/= T`; `0` if only tested by
  `\in Nat`), capped at `i32::MAX - 1`. Each projected counter must have at least one `add(d)` with
  `d > 0` and must not be statically proved `<= cap` across `Init`, `Next`, and `CONSTRAINT`;
  every accepted saturation additionally requires a merge witness from the bounded merge probe.
  A counter that no accepted predicate reads keeps `cap = 0`, which forgets it entirely, so an
  unread monotone step counter is reduced to a constant `VIEW` component.
  Action constraints and `[][A]_sub` action properties are permitted when counter-free (gated by
  the bounded merge probe).

### Lowered Rule & Lean Certificate

- **`ThresholdCounterCertificate.lean` (`GeneratedThresholdCounter`):** models concrete state as
  `C × (Fin SlotCount → Nat)` and projects via `saturate cap n := fun i => min (n i) (cap i)`.
  `Cmp.eval_commutes` proves every comparison commutes with `min · (cap i)` when
  `Cmp.reqCap op t ≤ cap i`; `Test.eval_commutes` lifts this to Boolean combinations; and
  `Transfer.eval_commutes` proves `keep`, `reset`, `add`, and `ite` commute with `saturate`.
  `Model.certificate` discharges `Certificate`, `optimization_correct`, `specification_correct`,
  `counterexample_lifts`, and `deadlock_preserved` (plus `ConstrainedCertificate` obligations when
  constraints, init properties, or action checks are present).
- **Runtime `VIEW`:** installs `0` (when `cap == 0`) or `IF c >= cap THEN cap ELSE c` for scalars,
  and `[k \in DOMAIN m |-> 0]` or `[k \in DOMAIN m |-> IF m[k] >= cap THEN cap ELSE m[k]]` for
  fixed-domain maps.

### Refusals & Trusted Computing Base (TCB)

- **Refusals:** decrements (`c - 1`), negative seeds/resets/deltas, cross-counter comparisons
  (`c1 < c2`) or copies (`c1' = c2`), raw counter escapes into retained state, primed counter reads
  outside the single binding, duplicate or membership bindings, out-of-domain map indices, caps
  exceeding `i32::MAX - 1`, counters appearing in action constraints or action properties,
  already-bounded (`<= cap`) non-profitable counters, and saturations whose bounded merge probe
  finds no merged admitted state.
- **TCB:** shares the five cross-cutting boundaries above (Rust HIR lowering/normalization,
  totality of retained semantic leaves and pure recursive helpers, `VIEW` evaluation, and offline
  Lean verification). When any projected counter is not statically proved `<= i32::MAX`, the rule
  records mathematical natural-number counter semantics (eventual 32-bit overflow need not be
  preserved; bypassed by `-tlc`).

## Finite counter export

`tlx optimize Spec.tla -output DIR` (`crates/tlx-cli/src/optimization.rs`) transforms an unbounded
natural-number counter specification into a finite standalone model (`Optimized.tla`,
`Optimized.cfg`, `Optimization.lean`, and `optimization.txt`) without invoking Lean or a model
checker or claiming source safety. See [proofs/counter/README.md](../proofs/counter/README.md).

### Scope

- One or more scalar natural-number variables initialized to configured natural literals (`Init`
  conjunction), `Next` as a disjunction of guarded actions with exactly one update per variable
  (`UNCHANGED`, reset to `0`, or `c' = c + 1`), guards and state invariants formed from Boolean
  combinations (`/\`, `\/`, `~`, `=>`) of `c op literal` (`=`, `/=`, `<`, `<=`, `>`, `>=`), true
  constant `ASSUME`s, global scalar integer constants, and `CHECK_DEADLOCK FALSE`. Normalization
  expands first-order calls, `INSTANCE` substitutions, and `LET`s within a 100,000-node / depth-128
  budget.

### Pipeline, Lowered Rules & Lean Certificate

The implementation in `crates/tlx-sema/src/optimize/` separates checking projections from the
two-stage immutable-pass export pipeline:

| Module | Responsibility |
|---|---|
| `lower.rs`, `ir.rs`, `analysis.rs` | Normalize configured HIR into closed natural/finite counter IR; lazily compute observation thresholds and constant candidates (invalidated on every committed mutation) |
| `passes.rs`, `constant.rs`, `simplify.rs`, `dead.rs`, `counter.rs` | Stage 1 fixed-point cleanup (`constant`, `simplify`, `dead`) followed by Stage 2 threshold saturation (`counter`, `simplify`, `dead`), up to 64 rounds per stage |
| `verify.rs`, `verify_cleanup.rs` | Independently check IR structure, before/after correspondence, full-domain comparison partitions, complete update vectors, and whole-model finite-domain closure |
| `certify.rs`, `certify/`, `PipelineCertificate.lean` | Emit closed natural-valued before/after state predicates for every committed pass, prove inductive singleton/interval domains and `alpha` correspondence in Lean arithmetic, and compose passes |
| `emit.rs` | Emit collision-free `Optimized.tla`, `Optimized.cfg`, and `optimization.txt` (written last after all checks succeed) |
| `phase.rs`, `phase/`, `lean.rs`, `OrbitQuotient.lean` | Checking projections (`phase/erasure/`, `phase/history/`, `phase/age/`, `phase/ordered/`, `phase/sequence/`, `phase/liveness/`, `phase/threshold/`, `phase/fresh_alloc_sym/`, `phase/confluence/`, `phase/sweepline/`) and symmetry certificates (`phase/equiv_sym/`, `phase/choose_sym/`, `phase/temporal_sym.rs`, `phase/sym_totality/`, `SubgroupSymCertificate.lean`) |

Each export pass has an independent validator and closed Lean proof obligation:

- **Constant-state propagation (`constant.rs`):** proves a singleton domain solely from `Init` and
  all remaining actions (`reset` preserves constancy only when `Init` is `0`), folds its comparisons,
  and rewrites updates to `UNCHANGED`, never relabeling a saturated representative (where `0` may
  represent an unbounded counter) as an exact singleton.
- **Predicate simplification (`simplify.rs`):** folds domain-determined comparisons and Boolean
  identities; `verify_cleanup.rs` partitions each comparison's full domain at `literal` and `literal
  + 1` (never relying on interval endpoints, which would miss interior `=` matches).
- **Dead-action elimination (`dead.rs`):** drops actions whose guard is literal `FALSE` in source
  order. If all actions disappear, `emit.rs` outputs a false state guard conjoined with an explicit
  `UNCHANGED` tuple to preserve action level (TLC rejects constant `Next == FALSE`), and expresses
  any `FALSE` invariant as `v0 /= v0` so TLC checks it on initial states instead of rejecting the
  `.cfg`.
- **Counter saturation (`counter.rs`):** selects cap `K` from remaining guards and invariants (`K >=
  T` for `< T` / `>= T`; `K > T` for `= T`, `/= T`, `<= T`, `> T`; `0` if unobserved) and applies
  `alpha(c) = min(c, K)` (`alpha(c + 1) = min(alpha(c) + 1, K)`, `alpha(0) = 0`), rewriting `c' = c
  + 1` to `IF c < K THEN c + 1 ELSE K` (retaining a self-loop at `K` and testing `< K` before adding
  so maximum caps never overflow).
- **`PipelineCertificate.lean`** lifts each committed pass's Lean-arithmetic proof to reachable
  systems and composes them into a final unrestricted source-to-target safety theorem, stuttering
  safety, counterexample existence, and reachable plain-`Next` deadlock correspondence.

To add an export pass, implement `Pass` in a dedicated module, add exhaustive independent validation
in `verify.rs`, emit and prove its actual before/after IR in `certify.rs` (never reusing an
unrelated certificate), and register it in `Pipeline::default` with positive, refusal, and
corrupted-evidence tests. For a new checking reduction, analyze resolved HIR without rewriting
executable actions, prove a connected `*Certificate.lean` module, and demonstrate state reduction on
an external specification before adding shared abstractions.

### Refusals & Trusted Computing Base (TCB)

- **Refusals:** cross-counter comparisons or copies, decrements, structured values, quantifiers,
  recursive/higher-order calls, unsupported expressions even inside syntactically dead branches,
  enabled deadlock checking, temporal properties, constraints, `VIEW`/`SYMMETRY`, `ALIAS`,
  `POSTCONDITION`, `_POSSIBLE`, existing output directories, and non-convergence. Semantic refusal
  creates no destination directory.
- **TCB:** frontend parsing/HIR resolution, restricted IR lowering (`lower.rs`), TLA+ emission
  (`emit.rs`), and whichever model checker later runs `Optimized.tla`. Mathematical natural
  saturation eliminates concrete 32-bit counter overflow, and exported traces describe the abstract
  graph (`optimization.txt` is explanatory documentation, never a reusable authorization token).

## Well-founded tau-confluence action prioritization

When a specification has deterministic local staging, countdown, 2D single-writer, or monotone
set-accumulation right-mover actions (`tau`) that commute with sibling `Next` disjuncts, `tlx`
(default mode unless `-noproject` is passed, and `-optimize`) can reduce explored interleavings
without changing state fingerprints (`crates/tlx-sema/src/optimize/phase/confluence/`). Unlike state
projections, tau-confluence prioritization restricts the transition relation `nextRed` directly:
certified `tau` actions are reordered to leading action indices `0..tau_action_count`, and whenever a
prioritized `tau` action yields its unique successor on a state `s`, remaining `Next` disjuncts are
skipped on `s` identically in `-interp`, `-compile`, and value-store GC loops
(`Model::prioritized_action_count`).

- **Multi-dimensional slots, `SetUnion`, and one-sided right-movers:** consumes
  `phase/action_dep`'s shared `SlotLayout` (`SlotTree`) to flatten finite 1D/2D/3D nested maps and
  fixed-schema records into leaf `Phase`, `Data`, `Nat`, and `Set` slots (`SCount`). Alongside
  symmetric disjointness and generalized leading mutual-exclusion guards (`guardPhaseAllow` for
  `PhaseEq`/`PhaseNe`/`PhaseIn`, and `guardNatLo`/`guardNatHi` for `NatCmp`), `Set` slots classify
  updates as `keep` / `union` (`SetUnion`) / `other`: associative-commutative `SetUnion` writes
  commute with each other and right-commute one-sidedly with sibling upward-monotone set guards
  (`MonoGuard` / `SymMonoGuard`: `x \in S`, `\E x \in S : P(x)`, `T \subseteq S`,
  `Cardinality({x \in S : P(x)}) >= k`, `\land`, `\lor`, plus hoisted non-tau existential witnesses
  `ActWitness`). Anti-monotone set invariants (`S \in SUBSET T`, `S \subseteq T`,
  `\A x \in S : P(x)`, `x \notin S`, `S = {}`) are tracked via `antiMonoObsSet` so backward safety
  (`safe u -> safe s`) holds across `SetUnion` steps without requiring invariance of the set slot.
- **Certificate (`ConfluenceCertificate.lean`):** proves `confluence_safety_iff`,
  `confluence_specification_iff`, `confluence_counterexample_lifts`, and `confluence_deadlock_iff`
  over `System State`, and lifts the same theory to `ConstrainedSystem State` (`Rules.lean`) via
  `ConstrainedConfluenceCert`, proving `constrained_optimization_correct`,
  `constrained_init_counterexample_lifts`, `constrained_step_counterexample_lifts`, and
  `admitted_deadlock_preserved`. `ConstrainedConfluenceCert` preserves `tlx-runtime`'s exact
  boundary-check semantics (`ConstrainedSafe` checks `safe t /\ actionSafe s t` on every successor
  `t` of an `AdmittedReachable` state `s`, even when `~constraint t` or `~actionConstraint s t`) by
  requiring `tau_constraint_iff` (tau actions never cross `CONSTRAINT`), `tau_actionConstraint`,
  `tau_actionSafe`, and `tau_safe_bwd`. Separation of `tauAll` from `tauPrio` (least-index enabled
  `tau`) lets well-founded normalization terminate at a `tauPrio` normal form and close 1-step
  diamonds cleanly without circular premises. Each lowered `SlotModel` discharges `guardReadsOk`,
  `tauNatConsistent`, `allCommute`, `allMeasureDecrease`, `allObsPreserved`, `allConsPreserved`,
  `allActConsPreserved`, and `allActSafePreserved` in Lean's kernel via `by decide`.
- **Composed certificate (`ConfluenceSymCertificate.lean`, `GeneratedConfluenceSymmetry`):**
  when the joint certificate succeeds, lifts both unconstrained and constrained well-founded
  tau-confluence onto equivariant full-product, declared `.cfg` `SYMMETRY`, and constant-stabilizing
  subgroup orbit quotients (`EquivRule.OrbitQuotient`) with recursive 2D/3D `VarLayout` maps/records,
  `SetUnion` + `SymMonoGuard`, anti-monotone set invariants, and sort-separated `SymGroupKind::Int`
  scalarsets (`theorem sorts_valid : checkConfluenceSymModelSorts ... = true := by decide`),
  discharging `symmetry_constrained_certificate`, `constrained_certificate`,
  `constrained_optimization_correct`, and `orbit_key_equivalent` over one shared `SlotModel`.
- **Evidence:** see [proofs/confluence/README.md](../proofs/confluence/README.md) for the tracked
  `StagedPipeline.tla` (`577 -> 43` standalone / `25` composed generated states via `Prep` + `Drain`),
  `ConstrainedSetClock.tla` (constrained 2D channels + `SetUnion` + declared `.cfg` `SYMMETRY` /
  `SymGroupKind::Int`, `5,809 -> 55` generated, `1,331 -> 34` distinct states), and the unchanged
  upstream `SlushProtocol/Slush.tla` (`SlushSmall.cfg`) release benchmark (1,621,541 -> 1,026,459
  generated, 274,678 -> 255,302 distinct, 1.44x compiled / 1.52x interpreted single-worker speedup).
- **Refusals & TCB:** fails closed on non-reflexive `ACTION_CONSTRAINT` or `AngleAction` (`<<A>>_v`),
  temporal/liveness properties, non-identity `VIEW`, `ALIAS`, `POSTCONDITION`, `_POSSIBLE`, `-tlc`,
  nondeterministic `tau` actions, cyclic measures, `tau` actions that cross `CONSTRAINT` or
  distinguish checked invariants/action constraints/action properties, non-monotone sibling reads of
  `SetUnion`-updated set slots, and sibling mutex guards preceded by non-total conjuncts (so runtime
  evaluation errors in skipped siblings are never hidden). Eligible symmetry groups for direct
  composition are full products, declared `.cfg` `SYMMETRY` groups, and constant-stabilizing
  subgroups of `Model`, opaque `Str`, or sort-separated `Int` scalarsets (fresh-slot allocator /
  `CHOOSE` orbit-simulation groups remain outside that subset). Eligibility alone does not install a
  joint reduction: `ConfluenceSymCertificate.lean` (`GeneratedConfluenceSymmetry`) composes directly
  only when the joint certificate succeeds (normalization recovers exactly the installed leading tau
  actions, every moved sort is used in lowering, sort-separation passes for `Int` groups, and all
  composed obligations pass). Under an active declared `.cfg` `SYMMETRY`, failing joint
  certification reverts cleanly to verbatim declared search (never leaving an uncertified
  prioritization installed over `SYMMETRY`). For automatic symmetry, if the joint certificate
  declines while standalone certified symmetry still succeeds, `autosym` compares the tau-confluence
  graph against the symmetry-only graph on its bounded probe (`1,024` states, depth `8`, `20,000`
  edges, `20 ms`) and keeps the symmetry-only graph unless the projection probe is strictly smaller
  (symmetry wins ties and inconclusive probes). HIR lowering, domain and inductive non-negativity
  analysis, leading-guard extraction, runtime prioritized dispatch, and offline Lean checking remain
  in the TCB.

## Zero-regress sweep-line progress measures

When a specification has monotone non-negative integer counters, append-only sets, or growing
function/bag domains (`crates/tlx-sema/src/optimize/phase/sweepline/`), `tlx check -optimize`
synthesizes and Lean-certifies a zero-regress monotonic progress measure
`Ψ(s) = min(u32::MAX, Σ m_j(s))` backed by `tlx_runtime::ProgressMeasure` across both `-interp` and
`-compile` (`TLX_PARANOID=1` cross-checks encoded layout evaluation against dynamic-value
evaluation on every state). Instead of quotienting states, sweep-line partitions BFS exploration by
stratum `Ψ(s)` and clears the active `FpSet` at each closed stratum barrier, bounding resident
fingerprint memory by the peak single-stratum distinct count while preserving exact safety
verdicts (`V-safe`), genuine concrete counterexamples (`CEX`, which need not be BFS-shortest or the
same first violation as plain BFS), complete state coverage (`Complete`), and completed-search
distinct and generated counts over the same underlying graph (matching `N-dist` and `N-gen` against
`-tlc` on completed runs without quotienting, or matching the active symmetry/projection quotient's
completed counts when composed; early stops on a violation may report lower `distinct` if safe
forward-stratum successors were staged before the violation and their stratum never opened; see
[reductions.md](reductions.md) and [proofs/sweepline/README.md](../proofs/sweepline/README.md)).

- **Supported monotone components:** inductively non-negative scalar variables (`x`), fixed-schema
  record fields (`r.epoch`), fixed-domain 1D/2D map sums (`sum(m[*])`, `sum(m[*][*])`), 1D/2D
  map-of-records field sums (`sum(m[*].term)`, `sum(m[*][*].cnt)`), symmetry-fixed 1D map entries
  (`m[k]`), monotone append-only set cardinalities (`|s|`, `sum(|m[*]|)`, `sum(|m[*][*]|)`), and
  growing function/bag domain cardinalities (`|DOMAIN f|`). Monotonicity covers `UNCHANGED`,
  non-negative additive increments (`+ c`, `+ nonneg`), `IF`-encoded `max` / guarded `>=`
  assignments, monotone set unions, and domain-growing `@@` / `BagCup` / `BagUnion` updates.
- **Certificate (`SweepLineCertificate.lean`, `GeneratedSweepLine`):** models unit-weight
  `rawProgress` over `Int`-typed numeric slots (preventing saturating-`Nat` subtraction loopholes),
  finite-set slots, domain slots, and full residual state `DCount` so equal-progress states remain
  distinguishable. Kernel-checked (`by decide`) finite tables discharge `nonEmptyMeasure`,
  `initNonNegOk`, `natMonoOk`, `setMonoOk`, `domMonoOk`, and per-generator permutation bijections
  (`natPermLeftInv`/`RightInv`, `setPermLeftInv`/`RightInv`, `domPermLeftInv`/`RightInv`), proving
  `progress_monotone`, `no_regress_reachable`, `stratum_closed_unreachable`,
  `admitted_stratum_closed_unreachable`, `progress_orbit_invariant` (via `finSum_perm`), and
  identity `Certificate` / `ConstrainedCertificate` preservation over both `System` and
  `ConstrainedSystem`.
- **Orthogonal composition:** runs after state projection and symmetry selection settle. Candidate
  terms are restricted by `SweepLineSymContext` (`G`-invariance across active `Model`, `Str`, and
  `Int` symmetry groups and explicit generators) and `SweepLineFilter::from_view` (retaining only
  whole variables, tuples, scalar record fields, and full-domain 1D/2D map-of-records fields that
  factor identically through any installed `VIEW`, such as `PhaseField` or `Erasure`). Installed as
  an orthogonal `ReductionPipeline` stage only when the bounded BFS probe (`<= 4,096` admitted
  states, `<= 65,536` enumerated states, `25 ms`) witnesses at least two reachable strata.
- **Refusals & Trusted Computing Base (TCB):** fails closed on `-tlc`, `-noproject`, temporal /
  liveness properties, representative-ordered runs, `TLCExt!Trace`, `_POSSIBLE`, `POSTCONDITION`,
  `ALIAS`, `OrderedProjection`, lowered `-maxSetSize`, `.cfg` zero-arity `Def = value` bindings,
  transitive order-sensitive/stateful effects (`TLCGet("level")`, `TLCGet`/`TLCSet`, `Print`,
  randomness, I/O) in `Init`/`Next`/checks/`VIEW`, constant (single-stratum) measures, and any
  runtime regress (which aborts fail-closed with a concrete `ModelError` trace). HIR lowering and
  slot-effect inference (`phase/action_dep/`, `phase/nonneg.rs`, `phase/sweepline/`), shared runtime
  progress evaluation (`tlx-value`, `tlx-layout`, `tlx-eval`, `tlx-compile`), `tlx-runtime`
  stratum staging/eviction, and offline Lean checking remain in the TCB.

## Guard-based stubborn sets and BFS sleep-set POR

`stubborn-por` (`crates/tlx-sema/src/optimize/phase/por/`,
[proofs/por/README.md](../proofs/por/README.md)) synthesizes and Lean-certifies guard-based
necessary-enabling-set (NES) stubborn sets combined with multi-arrival BFS sleep-set propagation
and the parallel GSEA Open/Closed cycle proviso (`tlx_runtime::TransitionPor`) under `-optimize`
(unless `-tlc` or `-noproject` is passed). Unlike state-projection quotients, POR reduces both
generated transitions and intermediate distinct states by pruning commutative interleavings while
preserving safety invariants, state/action constraints, action properties, and deadlock verdicts
across `1w`–`16w` and across both `-interp` and `-compile` (`TLX_PARANOID=1`).

- **Fine-grained action splitting (`<= 64` ground actions):** before POR synthesis,
  `Interp::split_actions_for_por` extends TLC-style top-level splitting by also distributing
  multi-branch conjuncts after pure action-free leading guards (`g_0 /\ ... /\ B /\ tail`) and
  pure action-free `IF cond THEN A ELSE B` branches while preserving exact evaluation and
  error-short-circuit order. Split actions are installed onto the model only if `stubborn-por`
  commits; exceeding `MAX_POR_ACTIONS = 64` or encountering non-constant domains falls back cleanly.
- **Shared dependency algebra & NES precision:** reuses `phase::action_dep` (`SlotLayout`,
  `ActionFootprint`, `record_non_union_set_reads`, `effect_can_enable`, `SymContext`) over
  multi-dimensional flattened Phase, Data, Nat, and Set slots (including 2D/3D maps such as
  `disk[d][p]` and append-only message sets `msgs \cup {[type |-> "1a", ...]}`). Pairwise
  independence holds whenever two distinct actions have disjoint read/write slot footprints, perform
  pure commutative `SetUnion` appends without reading the set, or carry mutually exclusive leading
  guards where neither action can enable the other's guard (preserving unconditional BFS sleep-set
  soundness). `SetHasTag` NES analysis tracks static record `type` tags added by `SetUnion` so
  unrelated senders are excluded from a receiver's necessary enabling set.
- **Certificate (`StubbornPorCertificate.lean`, `GeneratedStubbornPor`):** kernel-checked
  (`by decide`) compact bitmask tables and balanced binary dispatch discharge `writesNatMaskOk`,
  `writesSetMaskOk`, `unionSetMaskOk`, `phaseWritersOk`, `hasIndepPair`, `indepIrrefl`,
  `indepSymm`, `indepSound`, `nesSound`, `interferenceSound`, `invisibleSound`, `guardReadsOk`,
  and symmetry bijection and equivariance obligations (`actPermLeftInv`, `actPermRightInv`,
  `indepEquiv`, `invisibleEquiv`) across the full `<= 64`-action range, proving
  `independent_diamond`, `nes_sound`, `orbit_equivariant`,
  `sleep_sets_preserve_reachable_and_deadlock`, `stubborn_gsea_preserves_safety_and_deadlock`,
  and the unified combined search theorems
  `combined_stubborn_sleep_gsea_preserves_safety_and_deadlock` and
  `constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock` (covering combined
  stubborn selection, multi-arrival BFS sleep-set propagation, delta wakeups, GSEA cycle proviso,
  and supported certified quotients) over both `System` and `ConstrainedSystem` (the latter
  requiring stutter-accepting `ACTION_CONSTRAINT` / `ACTION_PROP` and constraint preservation on
  independent pairs).
- **Runtime selection, shared guard evaluator & precedence:** `EvalPorPlan` compiles guard atoms
  once and evaluates them through a single semantic owner (`tlx_value::por_guard` for `-interp`,
  direct encoded-word and `ValueStore`-handle `tlx_layout::layout_tree::por_guard` for `-compile`,
  cross-checked per state under `TLX_PARANOID=1`). In `-compile`, scalar (`Bool`/`Int`/`Atom`),
  `Fcn`, `Record`, `Tuple`, `Seq`, `Union`, `Set` (both enumerated and bitset — the latter borrowing
  from the node's one-time cached element universe table on `SetHasRecordTag`), `Map` (`Dense`
  with scalar/rankable keys and `Sorted` with scalar keys), and immediate `Ref` paths avoid full
  value decoding and per-call heap allocation; rare `Kind::Dyn`, non-immediate `Ref` index keys,
  and non-scalar leaf equality comparisons fall back to decoding/thawing that leaf value. Guard
  evaluation fails open (`true`, potentially enabled) on unexpected shapes or missing keys/fields
  so POR never hides a TLA+ runtime error. At each state (when strict stubborn selection is
  enabled), stubborn closure starts from potentially enabled invisible seeds, adding
  minimum-cardinality falsified-guard `nes_masks` for guard-disabled actions (which need not be
  invisible) and `interference_masks` for potentially enabled invisible actions. Bounded probing
  (`<= 1,024` admitted states, `20 ms`, under RAII `ProbeScope`) checks whether strict stubborn
  selection witnesses a state where a selected action admits a non-closed successor and an
  unselected action admits a distinct successor:
  - Active `tau-confluence` (`tau_action_count > 0`) stays in place (`stubborn-por` declines).
  - Active stubborn-set pruning (`stubborn_active == true`) takes priority over
    `sweep-line-progress` (reporting `stubborn+sleep` when sleep sets are enabled or `stubborn-only`
    when coarse fingerprints/symmetry disable raw sleep masks).
  - Otherwise `sweep-line-progress` runs first; sleep-sets-only `stubborn-por` installs only when
    `sweep-line-progress` declines and sleep sets are enabled (`!coarse_fingerprint() ||
    sleep_set_coarse_safe()`), disabling strict stubborn selection at runtime
    (`stubborn_enabled = false`) and reporting `sleep-sets`.
  - See [scale.md](scale.md) section 4.1 for `PorTable`'s half-`-maxmem` slot cap, frozen-shard
    full-expansion fallback, and mutual exclusion with sweep-line stratum eviction.
- **Symmetry, `VIEW`, refusals & Trusted Computing Base (TCB):** composes orthogonally with
  certified symmetry (`Model`, `Str`, `Int` groups and explicit generators via Emerson–Jha–Peled
  orbit equivariance; when any generator permutes action indices, `sleep_set_coarse_safe()` returns
  `false` so raw sleep masks stay off while stubborn sets + GSEA remain active) and with certified
  state projections (except `OrderedProjection`; sleep sets stay enabled on bijective
  `IdentityTuple` `VIEW`s and `unobserved-state-projection` / `derived-state-projection`, and
  disable conservatively on other quotients). Fails closed on `-tlc`, `-noproject`, uncertified /
  lossy user `VIEW`s (`OmittingTuple`, `Custom`), temporal/liveness properties, representative-ordered
  runs, `TLCExt!Trace`, `_POSSIBLE`, `POSTCONDITION`, `ALIAS`, lowered `-maxSetSize`, non-stuttering
  `ACTION_CONSTRAINT` / `ACTION_PROP`, and order-sensitive/stateful effects (`TLCGet`/`TLCSet`,
  `Print`, randomness, I/O). Observed `-dump` traversals bypass `stubborn-por` (and
  `sweep-line-progress`): under `-interp -optimize -dump` neither stage is installed or reported,
  while under `-compile -optimize -dump` the main search uses POR and the separate dump replay runs
  without POR (potentially traversing a much larger graph than the reduced main search, with a dump
  header matching only reductions active during the dump pass; see [usage.md](usage.md) section
  9.1). HIR lowering, fine-grained action splitting, shared guard evaluation,
  `tlx-runtime`'s `PorTable` / GSEA cycle-proviso driver, and offline Lean checking remain in the
  TCB.

## Sender-anonymous message-count projection

`message-count-projection` (`crates/tlx-sema/src/optimize/phase/msg_count/`,
[proofs/msg_count/README.md](../proofs/msg_count/README.md)) implements Konnov–Widder
message-counting abstraction for fault-tolerant distributed protocols whose per-process received
message buffer `R \in [Idx -> SUBSET Elem]` (or scalar `R \in SUBSET Elem`) is bounded inductively
by a broadcast pool `B` (`R ⊆ B`), where each message carries observed tag fields `T` alongside
unobserved sender/identity fields `U`. Replacing `R` in the fingerprint `VIEW` with nested curried
per-tag bucket cardinalities (`[i \in Idx |-> [t_1 \in D_1 |-> ... Cardinality({m \in R[i] : ...})]]`)
yields an exact non-stuttering strong bisimulation while preserving full concrete states for action
execution and counterexample replay.

- **Exact static bounds & element shapes:**
  - `MAX_ELEM_FIELDS = 16`, `MAX_TAG_FIELDS = 4`, `MAX_TAG_DOMAIN_SIZE = 64` (`∏_{f ∈ T} |D_f| <= 64`),
    unobserved domain size `|D_U| = ∏_{f ∈ U} |D_f| >= 2`, and indexed buffer domain `|Idx| <= 64`
    mutually comparable atoms.
  - Elements `Elem` are either a single fixed-schema record `[f_1 : D_1, ..., f_m : D_m]` (`2 <= m <= 16`)
    or a direct-arity flat tuple `D_1 \X ... \X D_m` over non-empty finite comparable atom sets.
    Nested non-atomic Cartesian products such as `({1, 2} \X {1, 2}) \X {0}` (actual arity 2, not 3)
    are refused in both element-shape inference and `TypeOK` discharge.
  - Constant pools (`PoolSpec::ConstExpr`) must pass `const_eval::is_closed_pure_expr` under a
    strict non-modal policy (rejecting `Var`, `ENABLED`, `Prime`, `Unchanged`, `CHOOSE`, lambdas,
    `@`, volatile builtins, unexpanded `Apply`/`Let`, and free locals).
- **Inductive subset, pool monotonicity & point-update soundness:**
  - Every `Init` branch establishes `R ⊆ B` (`empty`, `eqPool`, or `subsetPool`), requiring
    single-variable `BoundVars::Many([_])` comprehensions.
  - Every `Next` branch classifies `R'` as `frame`, `insertFresh`, `insertAny`, `insertSubset`,
    `resetIdx`, or `resetAll`, stripping `R` from arbitrarily nested `UNCHANGED` tuples via
    `collect_unchanged_excluding` (failing closed on non-variable `UNCHANGED` expressions).
  - Pool monotonicity (`B ⊆ B'`) is kernel-checked (`stepOk`) on every non-`resetAll` branch;
    only `resetAll` permits simultaneous pool shrinking (`B' = B \ {m}` alongside `R' = [i \in Idx |-> {}]`).
  - Point updates (`[R EXCEPT ![ix] = ...]` and `[j \in Dom |-> IF j = ix THEN ... ELSE R[j]]`)
    reject binder-dependent target indices (`mentions_local(&ix, j)`, refusing multi-receiver
    fixed-point writes such as `IF j = route[j] THEN ...`), substitute `j -> ix` before `j` leaves
    scope, and require `is_idx_guaranteed_in_domain` (proving `ix ∈ Idx` via static domain or
    explicit branch guards, refusing unguarded out-of-domain indices such as `i \in 0..2` over
    `Proc = {1, 2}`).
- **Tag-only observation & fair temporal liveness:**
  - Proved-inductive `R ⊆ B` and direct-arity `TypeOK` domain-membership conjuncts are forward-discharged
    in state predicates (`INVARIANT`, `init_props`, `CONSTRAINT`, temporal state atoms).
  - Every remaining read of `R` (and receipt element `m` in `m \in B \ R[i]` or `m \in B /\ m \notin R[i]`,
    as well as state-only existential receipt guards `\E m \in R[i] : P(m)` in `Next`) must depend
    solely on `m|_T` via `DOMAIN R`, `Cardinality`, `= {}` / `/= {}`, `\E` / `\A`, or tag-only
    `SetMap` (refusing `CHOOSE` over buffer sets, raw set equality `R[i] = R[j]`, target indices
    referencing a `SUBSET` batch binder, or any read of `m|_U`). Every buffer-iterating quantifier,
    filtered buffer set, tag-only `SetMap`, and hoisted buffer guard must additionally pass strict
    `sym_totality::TotalityChecker` verification (32-bit overflow-free, domain-safe, and total from
    `Init`/`Next` alone) so concrete set iteration order cannot hide runtime errors.
  - `WF_sub(A)` / `SF_sub(A)` and `<<A>>_sub` / `[][A]_sub` subscripts are decomposed recursively
    via `decompose_fair_subscript` and `temporal_util::push_prime_to_vars`: computed tag-only leaves
    (such as `WF_<<Cardinality(R[1])>>(Next)`) rewrite to count expressions (`MapThenFoldSet` sums),
    while bare buffer leaves (`R` or constant `R[c]`) additionally require kernel-checked
    `stepBufPreservesBufEq` on every `Next` branch (refusing nondeterministic `subsetPool` resets).
- **Certificate, symmetry composition & merge-witness gating:**
  - Standalone runs instantiate `MessageCountCertificate.lean` (`GeneratedMessageCount`, over
    `FiniteBagPrelude.lean`, `PipelineCertificate.lean`, `TemporalLogic.lean`, and
    `TemporalProjection.lean`), proving `certificate`, `optimization_correct`,
    `specification_correct`, `counterexample_lifts`, `deadlock_preserved`, constrained counterparts
    when constrained, and `trace_projects`, `reduced_trace_lifts`,
    `temporal_optimization_correct`, and 2-round `reduced_lasso_lifts` when temporal.
  - Composed symmetry runs (automatic symmetry or declared `.cfg` `SYMMETRY`, covering disjoint
    products of full `Model`, opaque `Str`, and sort-separated `Int` scalarset groups) instantiate
    `MessageCountSymCertificate.lean` (`GeneratedMessageCountSymmetry` for safety and constrained
    safety; `GeneratedMessageCountTemporalSymmetry` for `WF`/`SF` fair temporal liveness) over one
    shared concrete source model (`MessageCountRule.Model` composed with `OrbitQuotient` via
    `Rules.lean`'s `compose` / `composeConstrained` and `TemporalSymBridge`), proving
    `msg_count_certificate`, `symmetry_certificate`, `orbit_key_equivalent`, `sorts_valid` (when any
    `Int` scalarset group is active, certifying `ScalarsetLayout`-guided `VIEW` canonicalization
    that permutes `IntKey` indices/tags while keeping leaf `Nat` bucket counts `Plain`), constrained
    counterparts when constrained, and `trace_projects`, `quotient_trace_lifts`,
    `temporal_optimization_correct`, `orbit_finite`, and constructive two-stage
    `quotient_lasso_lifts` when temporal.
  - Enabled in default mode (`ProjectionMode::DefaultSafe`, disabled by `-noproject` or `-tlc`)
    subject to the bounded merge-witness probe (`projection_merges`), and under `-optimize`
    (requiring a merge witness when action checks are active). Preserves checked 32-bit machine
    arithmetic. When symmetry composition does not certify the installed `VIEW` (for instance, an
    asymmetric computed fairness subscript `WF_<<Cardinality(rcvd[p1])>>(Next)` mentioning a moved
    key), declared `.cfg` `SYMMETRY` fails closed to verbatim declared search while automatic
    symmetry falls back to racing standalone `message-count-projection` against certified symmetry
    on its bounded probe. HIR lowering, totality checks, group closure, and runtime `VIEW` / orbit
    evaluation remain in the TCB.

## Lean output for checking

Default-mode certified reductions (automatic symmetry and Class-A projections) and explicit `-optimize` checking write standalone Lean 4
source (`crates/tlx-cli/src/proofs.rs`) before state exploration begins. Output paths (`-proofdir`
or `$TLX_CACHE/proofs` / `~/.cache/tlx/proofs`, with private per-user fallback) and write-failure
exit behavior are documented in
[configuration.md](configuration.md#command-line-options-tlx-check-spectla-options). When a single
reduction applies (or when `-optimize` selects no applicable rule, writing a valid `Rules.lean`
no-pass record), `tlx` writes `<hash>/Optimization.lean`. When orthogonal `ReductionPipeline` stages
compose (for example `phase-field-projection` + symmetry plus `sweep-line-progress`, or symmetry
plus `stubborn-por`), all stage
certificates are written into one content-addressed bundle directory: `<hash>/Optimization.lean` for
stage 0 and `<hash>/<idx>_<rule>.lean` siblings (such as `1_sweep-line-progress.lean` or
`1_stubborn-por.lean`) for each
subsequent stage, with every path printed before exploration starts.

Each generated file is self-contained (requiring only core Lean 4, tested with Lean 4.34.1, with no
Lake project, Mathlib, or network access): it embeds `Rules.lean`, the active `*Certificate.lean`
module(s), escaped audit strings of the source `.tla`/`.cfg` and normalized HIR, and the generated
model instance with its theorem checks. Independent HIR subexpressions that do not touch projected
or permuted state are represented as universally quantified semantic parameters over retained state
and branch-local bindings, proving the quotient for every total interpretation of those leaves
without re-encoding the entire TLA+ evaluator in Lean.

To verify a generated certificate with Lean and run its negative mutation checks (which confirm Lean
rejects broken reductions such as forgetting failed history prefixes or summary feedback, dropping
reduced successors, losing ordered-allocation anchors or phase transitions, inverting age ticks,
resets, deletions, deadlines, or `Test.select`/`Test.bind` bindings, or corrupting observations):

```sh
python3 proofs/check_generated.py --lean /path/to/lean --negative /path/to/Optimization.lean
```

Complementing the parametric compiler-generated certificates, the
[blob proof case study](../proofs/blob/README.md) provides a manually reviewed TLA+-to-Lean
formalization of all eight concrete database-blob actions, reachable map-lookup definedness, and
consistency-history reduction (with negative checks rejecting summaries that forget prior
consistency failures).

## Validation

- **`tlx-sema` unit and corruption tests (`crates/tlx-sema/src/optimize/tests.rs`,
  `crates/tlx-sema/src/optimize/cleanup_tests.rs`):** exercise source normalization, inductive
  constants, boundary/interior domain partitions, cascaded dead-action cleanup, failing initial
  invariants, projection and symmetry certificate emitters, and deliberate evidence/guard/update/
  invariant corruptions that the Rust verifiers and negative Lean checks reject.
- **`tlx-cli` and `tlx-eval` integration tests:** execute reduced and unreduced models across
  `-interp`, closure IR, JIT, and C backends with `TLX_PARANOID=1`, checking state-count reductions,
  concrete safety and deadlock trace reconstruction, `-tlc` bypass, temporal/configuration refusals,
  refusal without partial export artifacts, `choose_verdict` promotion, multi-group symmetry product
  selection, and mandatory Lean output persistence.
