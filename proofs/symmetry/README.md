# Connected symmetry certificates

The automatic symmetry pipeline supports disjoint products of full permutation
groups (2–7 model values, opaque strings, or sort-separated position-typed `Int`
scalarset keys per group, total group order at most 5,040) and constant-stabilizing
subgroups of the colored constant hypergraph through five connected Lean certificate
emitters:

1. **`EquivSymCertificate.lean` (`phase/equiv_sym/`):** unified equivariant value
   and keyed-state symmetry over closed recursive finite values and formulas
   (fixed/mixed maps, scalar/optional key slots, sets of keys, key-valued and nested
   maps, single- and multi-key records, bounded sequences/tuples, set comprehensions,
   `KSubset`, `IsInjective`, standard `Bags` multisets
   `EmptyBag`/`SetToBag`/`BagToSet`/`IsABag`/`BagIn`/`CopiesIn`/`(+)`/`(-)`/`BagUnion`/`\sqsubseteq`/`BagCardinality`/`BagOfAll`
   plus pure `BagsExt` helpers, commutative-associative finite folds
   `FoldSet`/`FoldFunction`/`FoldFunctionOnSet`/`MapThenFoldSet`/`FoldBag` and recursive
   `CHOOSE` `+`/`*`/`\cup`/`\cap` folds, and index-ordered sequence folds
   `FoldSeq`/`FoldLeft`/`FoldRight`/`FoldLeftDomain`/`FoldRightDomain`;
   non-bag/overflowing multiset operations and non-CA/overflowing folds fail closed).
   When strict totality declines because key-free operations depend on checked
   invariants (fixed-domain key-free `CHOOSE`, unbounded pointer-chasing `RECURSIVE`
   descent `IterRec`, invariant-guarded function/sequence indexing), the same
   `GeneratedEquivSymmetry` pipeline falls back to **`PartialEval.lean` +
   `PartialEquivSymCertificate.lean` (`PartialModel`)**, proving exact
   error-equivariant quotient soundness (`error_preserved`,
   `error_reachable_preserved`) while keeping moved-key value-position
   quantifiers/comprehensions and non-exhaustive `CASE` strictly total.
2. **`ChooseSymCertificate.lean` (`phase/choose_sym/`):** choice-irrelevant
   `CHOOSE` specifications (unique-witness key `CHOOSE` including `ChooseOne` and
   inductively proved at-most-one active key, projected uniform/constant-value
   `CHOOSE`, and commutative-associative recursive `CHOOSE` integer set-sum folds).
3. **`KeyedChooseEquivCertificate.lean` (`phase/choose_sym/keyed_fd/`):** keyed
   functional-dependency projected `CHOOSE` symmetry layered directly over
   `ChooseSymPrelude.lean` and `EquivSymCertificate.lean` (`EquivRule`). Covers
   order-dependent `CHOOSE` over multi-key message sets (`(keyFields) -> valField`)
   with 1D–ND keyed maps, one-shot guards, provenance-map witnesses, derived
   message tags, `KSubset` quorums, and `Maximum`/`Minimum` `Expr.foldSetAC` folds
   while preserving empty-witness errors and quantifying over an arbitrary
   un-permuted value ranking `valRank`.
4. **`SubgroupSymCertificate.lean` (`phase/equiv_sym/`):** constant-stabilizing
   permutation subgroups (order at most 720, universe at most 24 moved `ModelValue`,
   opaque `String`, and position-typed `Int` atoms) deduced from the colored constant
   hypergraph `Aut(C)`, covering coupled multi-sort mappings (such as `(c1 c2)(k1 k2)`
   fixing `c1 :> k1 @@ c2 :> k2`) and cyclic/dihedral ring automorphisms (`Z_N`,
   `D_N`, including integer rings).
   Every read constant structure is lifted into Lean `ConstVal` and every
   runtime generator is decidably verified (`generatorsValid consts generators = true`)
   so Lean rejects non-automorphic permutations violating coupled or ring constants.
5. **`FreshAllocSymCertificate.lean` (`phase/fresh_alloc_sym/`):** injective-memo
   fresh-slot allocator `CHOOSE` orbit symmetry and reconstructible `VIEW`s layered
   over `ChooseSymPrelude.lean`, `EquivSymCertificate.lean`, `OrbitQuotient.lean`,
   and `SubgroupSymCertificate.lean`. Covers order-dependent fresh-key allocation
   (`IF \E h \in K : tbl[h] = v THEN CHOOSE h \in K : tbl[h] = v ELSE CHOOSE h \in K : tbl[h] = Empty`)
   under an arbitrary universally quantified `valRank`, proving free-slot transposition
   orbit simulation (`StepBranchRel_sim`) jointly with constant-stabilizing coupled
   subgroups (`Aut(...) x Permutations(K)`) and reconstructible tuple `VIEW`s omitting
   the memo table (`tbl`) and/or `lastIndiff` cursor (`lastHash`). Enabled in default
   mode when the certified group is factorized, semi-factorized (`|H| <= 16`), or small
   explicit (`|G| <= 16`), and unconditionally under `-optimize`.

## Examples

- [Keyed.tla](Keyed.tla) ([Keyed.cfg](Keyed.cfg), [KeyedLarge.cfg](KeyedLarge.cfg)):
  two maps over the same process set, record-field writes, whole-payload resets,
  conditional values and nested key quantification. With `Keyed.cfg`, 64 concrete
  states become 20 permutation classes. With `KeyedLarge.cfg` (four processes,
  limit 30), 1,048,576 concrete states become 52,360 classes.
- [KeyedSeven.tla](KeyedSeven.tla) ([KeyedSeven.cfg](KeyedSeven.cfg)):
  the `S_7` case above the compiled plan cache's 720-element bound (7! = 5,040).
  A fixed-domain map of records with record-field writes and a conditional
  reset; 2,187 concrete states become 36 permutation classes.
- [ProductLarge.tla](ProductLarge.tla) ([ProductLarge.cfg](ProductLarge.cfg)):
  the product `Permutations(K) x Permutations(V) x Permutations(T)` with orders
  `4! x 4! x 3! = 3,456` over three independent fixed-domain maps; 2,048
  concrete states become 100 classes.
- [DeclaredProduct.tla](DeclaredProduct.tla) ([DeclaredProduct.cfg](DeclaredProduct.cfg)):
  a declared `.cfg` `SYMMETRY TxIdSymmetric` enlarged in the default mode by the
  independent `Key` and `Val` groups; one connected certificate covers
  `Permutations(TxId) x Permutations(Key) x Permutations(Val)`, and 256 concrete
  states become 48 permutation classes. `-tlc` and `-noautosymmetry` keep the
  declared group alone (128 classes).
- [ScalarSlot.tla](ScalarSlot.tla) ([ScalarSlot.cfg](ScalarSlot.cfg)):
  optional key slot `owner \in Proc \cup {"none"}` paired with a keyed map `pc`
  read and updated at `pc[owner]`. 108 concrete states become 28 classes.
- [ProductSets.tla](ProductSets.tla) ([ProductSets.cfg](ProductSets.cfg)):
  product group `Permutations(Client) x Permutations(Server)` over two keyed
  maps, a set of keys (`acked \subseteq Client \cup Server`) with `Cardinality`
  observation, and a set of single-key/key-free tagged records (`msgs`).
  39 concrete states become 17 classes.
- [MultiKeyMsgs.tla](MultiKeyMsgs.tla) ([MultiKeyMsgs.cfg](MultiKeyMsgs.cfg)):
  set and bounded sequence of two-key `[src, dst, ...]` records certified by
  `EquivSymCertificate`. 450 concrete states become 78 classes.
- [KeyValMaps.tla](KeyValMaps.tla) ([KeyValMaps.cfg](KeyValMaps.cfg)):
  key-valued map `[Proc -> Proc]`, set-valued map `[Proc -> SUBSET Proc]`, and
  nested matrix `[Proc -> [Proc -> BOOLEAN]]` certified by `EquivSymCertificate`.
  27 concrete states become 7 classes.
- [IntScalarset.tla](IntScalarset.tla) ([IntScalarset.cfg](IntScalarset.cfg)):
  sort-separated position-typed `Int` scalarset `Key = {1, 2, 3}` over fixed-domain
  maps `owner` and `count`. Only the `Value::Int` positions the certified
  `ScalarsetLayout` marks as `IntKey` permute; every other integer stays fixed, and
  `EquivSymCertificate` certifies `Permutations(Key)`. 270 concrete states become 52
  classes.
- [PartialPointerTree.tla](PartialPointerTree.tla)
  ([PartialPointerTree.cfg](PartialPointerTree.cfg)): pointer-tree model over
  `Permutations(Vals)` with ordered integer keys/nodes, fixed-domain key-free
  `CHOOSE`, unbounded pointer-chasing `RECURSIVE` descent (`IterRec`), `CASE ... [] OTHER`,
  and phase-correlated tuples certified via `PartialEval.lean` +
  `PartialEquivSymCertificate.lean` (`PartialModel`).
- [CfgValueOverride.tla](CfgValueOverride.tla)
  ([CfgValueOverride.cfg](CfgValueOverride.cfg)): `.cfg` value assignments on
  zero-arity definitions (`NoVal = NoVal`, `Slot = {0, 1}`, `Tag = "idle"`) that
  replace an unbounded `CHOOSE` and `Nat`, spliced in as `CfgLiteral` leaves with
  one override obligation per applied use site. 7 concrete states become 3
  classes under `Permutations(Proc)`.
- [FixedAtomSubsets.tla](FixedAtomSubsets.tla)
  ([FixedAtomSubsets.cfg](FixedAtomSubsets.cfg)): quorum sets over
  `Permutations(Value) x Permutations(Acceptor)` whose members mix acceptor keys
  with the fixed fake acceptor `fa1`; the stratified `k`-subset lowering emits
  `{Q \cup F : Q \in SUBSET Acceptor, |Q| \in K}` unions per fixed-atom
  stratum. 27 concrete states become 6 classes.
- [ChooseSym.tla](ChooseSym.tla) ([ChooseSym.cfg](ChooseSym.cfg)):
  inductively unique leader `CHOOSE`, projected uniform-value message `CHOOSE`
  (direct and `LET`-bound), and recursive `CHOOSE` integer set-sum fold
  (`TotalVotes`) certified by `ChooseSymCertificate`. 81 concrete states become
  22 classes.
- [KeyedFdChoose.tla](KeyedFdChoose.tla) ([KeyedFdChoose.cfg](KeyedFdChoose.cfg)):
  `PaxosCommit`-shape consensus protocol over `Permutations(RM) x Permutations(Acceptor)`
  with `Majority` quorums, recursive `CHOOSE` `Maximum` fold (`Expr.foldSetAC`),
  2-key functional dependency `(ins, bal) -> val` across one-shot `rmState`,
  2D provenance map `aState`, and derived `"phase1b"` witnesses discharging
  `(CHOOSE m \in mset : m.mbal = maxbal).mval` under `KeyedChooseEquivCertificate`.
- [FreshAllocChoose.tla](FreshAllocChoose.tla) ([FreshAllocChoose.cfg](FreshAllocChoose.cfg)):
  content-addressed fresh-hash allocator (`HashOf`) with coupled node/key constants
  (`PrivKeyOf`, `PubKeyOf`) and omitting `VIEW == <<ledger, received>>`. Under `-optimize`,
  automatic symmetry proves `Aut(Node, PrivKey, PubKey; order 2) x Permutations(Hash)` under
  `FreshAllocSymCertificate` (`GeneratedFreshAllocSymmetry`), reducing 609 concrete
  states to 289 orbit classes while preserving safety verdicts and concrete
  counterexample replay.
- [TupleView.tla](TupleView.tla) ([TupleView.cfg](TupleView.cfg)): a nested,
  reordered **declared** tuple `VIEW` built from zero-arity variable-group
  definitions (`View == <<logVars, serverVars>>`) that retains every variable.
  With `-noproject`, `EquivSymCertificate` covers the bijective tuple view and
  reduces 54 concrete states to 20 classes; in default mode, the identity tuple
  view additionally unblocks `unobserved-state-projection` composed with
  symmetry under `ErasedEquivCertificate` (10 classes).
- [TupleViewErased.tla](TupleViewErased.tla)
  ([TupleViewErased.cfg](TupleViewErased.cfg)): a declared tuple `VIEW` built
  from zero-arity variable-group definitions in non-declaration order that omits
  a certified-erasable `ghost` variable, composing `ErasedEquivCertificate` with
  the orbit quotient and keying the fingerprint by the orbit of the projected
  value.
- [TupleViewEquiv.tla](TupleViewEquiv.tla) ([TupleViewEquiv.cfg](TupleViewEquiv.cfg)):
  the same composition built from variable-group definitions over a set of
  two-key records, also certified by `ErasedEquivCertificate`.
- [CoupledIntKey.tla](CoupledIntKey.tla) ([CoupledIntKey.cfg](CoupledIntKey.cfg)):
  coupled `Client`/`Key` mapping `ClientPrimary == c1 :> 1 @@ c2 :> 2` whose
  constant-stabilizing automorphism subgroup `Aut(Client, Key; order 2)` permutes the
  model-value client and its position-typed `Int` key together; certified by
  `SubgroupSymCertificate`. 17 concrete states become 9 classes.
- [CoupledClientKey.tla](CoupledClientKey.tla)
  ([CoupledClientKey.cfg](CoupledClientKey.cfg)): coupled multi-sort mapping
  `ClientPrimary == c1 :> k1 @@ c2 :> k2 @@ c3 :> k3` whose constant-stabilizing
  automorphism subgroup `Aut(Client, Key; order 6)` permutes clients and primary
  keys simultaneously; certified by `SubgroupSymCertificate` over both
  `ModelValue` and opaque `String` scalarsets.
- [RingAut.tla](RingAut.tla) ([RingAut.cfg](RingAut.cfg)): directed 4-node ring
  `NextNode` whose cyclic automorphism subgroup `Aut(Node; order 4)` (`Z_4`) is
  automatically deduced, explicitly canonicalized, and certified by
  `SubgroupSymCertificate`.
- [ConfluenceSubgroup.tla](ConfluenceSubgroup.tla)
  ([ConfluenceSubgroup.cfg](ConfluenceSubgroup.cfg)): coupled two-sort pipeline
  `Assigned == w1 :> s1 @@ w2 :> s2 @@ w3 :> s3` whose deterministic local
  `Prep`/`Drain` tau steps compose with the diagonal automorphism subgroup
  `Aut(Worker, Slot; order 6)` under `ConfluenceSymCertificate.lean`
  (`GeneratedConfluenceSymmetry`), lifting well-founded tau-confluence onto
  `EquivRule.OrbitQuotient` for full-product (`../confluence/StagedPipeline.tla`),
  constant-stabilizing subgroup (`ConfluenceSubgroup.tla`), and constrained 2D +
  `SetUnion` + declared `.cfg` `SYMMETRY` / sort-separated `SymGroupKind::Int`
  (`../confluence/ConstrainedSetClock.tla`, discharging `symmetry_constrained_certificate`
  and `sorts_valid`) specifications.

A declared `.cfg` `SYMMETRY` that already factors into disjoint `Permutations(...)`
groups is enlarged by the same certified analysis in the default mode
(`DeclaredProduct.tla`); any failure keeps the declaration verbatim.

From the repository root:

```sh
cargo build --release
./target/release/tlx check proofs/symmetry/Keyed.tla -interp
./target/release/tlx check proofs/symmetry/DeclaredProduct.tla -interp
./target/release/tlx check proofs/symmetry/KeyedSeven.tla -interp
./target/release/tlx check proofs/symmetry/ProductLarge.tla -interp
./target/release/tlx check proofs/symmetry/ScalarSlot.tla -compile
./target/release/tlx check proofs/symmetry/ProductSets.tla -compile
./target/release/tlx check proofs/symmetry/MultiKeyMsgs.tla -compile
./target/release/tlx check proofs/symmetry/KeyValMaps.tla -compile
./target/release/tlx check proofs/symmetry/IntScalarset.tla -compile
./target/release/tlx check proofs/symmetry/CoupledIntKey.tla -compile
./target/release/tlx check proofs/symmetry/CfgValueOverride.tla -interp
./target/release/tlx check proofs/symmetry/FixedAtomSubsets.tla -interp
./target/release/tlx check proofs/symmetry/ChooseSym.tla -compile
./target/release/tlx check proofs/symmetry/TupleView.tla -interp -noproject
./target/release/tlx check proofs/symmetry/TupleView.tla -interp
./target/release/tlx check proofs/symmetry/TupleViewErased.tla -interp
./target/release/tlx check proofs/symmetry/TupleViewEquiv.tla -interp
python3 proofs/check_generated.py --lean lean --negative \
  /path/to/Optimization.lean
```

Use the actual Lean path printed by the check. Automatic symmetry emits it even
without `-optimize`. Normal checking never invokes Lean.

Six theorem audits (seven when inductive `ChooseSymCertificate` obligations are
present) cover initialization/successor/observation correspondence, safety,
stuttering specifications, concrete counterexamples, deadlocks and formal
orbit-key equivalence. Negative mutation checks in `proofs/check_generated.py`
verify that Lean rejects broken key/map/slot/value renaming, order-dependent
cardinality replacement, broken `CHOOSE` uniqueness/projection/fold premises,
deleted initial/successor classes and changed reduced observations. No custom
correctness axiom is permitted.

## Trusted computing base and refusals

Across `EquivSymCertificate`, `ChooseSymCertificate`, `KeyedChooseEquivCertificate`,
`SubgroupSymCertificate`, and `FreshAllocSymCertificate`, normalized `Init`, `Next`,
and `INVARIANT` formulas are lowered into closed finite value and formula IRs.
Source parsing and HIR lowering, forward domain and totality checking (`sym_totality`),
shape bijections, runtime group closure and minimum-key representative selection
remain trusted. Formal orbit equality is not a proof of the Rust minimum-key
implementation.

Unsupported shapes refuse cleanly: overlapping or unused groups, partial/pinned
subsets, unproved order-dependent `CHOOSE` or `SetToSeq` uses, partial/overflowing
operations rejected by `sym_totality`, and unknown or unbounded domains. Other
projection/symmetry combinations remain disabled; variable erasure is covered below.

## External corpus coverage

Unchanged specifications in the TLA+ Examples corpus are covered automatically
in the default mode:

- `transaction_commit/TCommit.tla` (`-config proofs/symmetry/TCommit.cfg`, 6 RMs):
  792 concrete → 34 reduced (`Permutations(RM)`).
- `transaction_commit/TwoPhase.tla`: 288 → 80 (`Permutations(RM)`).
- `transaction_commit/2PCwithBTM.tla`: 1,245 → 309 (`Permutations(RM)`).
- `byihive/VoucherLifeCycle.tla`: 64 → 20 (`Permutations(V)`).
- `byihive/VoucherCancel.tla`: 4,199 → 401 (`Permutations(V) x Permutations(H) x Permutations(I)`).
- `byihive/VoucherRedeem.tla`: 4,199 → 401 (`Permutations(V) x Permutations(H) x Permutations(C)`).
- `byihive/VoucherTransfer.tla`: 4,197 → 401 (`Permutations(V) x Permutations(SH) x Permutations(DH)`).
- `SpecifyingSystems/AsynchronousInterface/AsynchInterface.tla`: 12 → 4 (`Permutations(Data)`).
- `SpecifyingSystems/AsynchronousInterface/Channel.tla`: 12 → 4 (`Permutations(Data)`).
- `SpecifyingSystems/TLC/ABCorrectness.tla`: 20 → 10 (`Permutations(Data)`).
- `acp/ACP_SB_TLC.tla`: 54,944 → 10,100 (`Permutations(participants)`).

These are correctness coverage counts, not timing claims for small models.

## Fixed-schema nested record-leaf erasure

[ErasedRecordFields.tla](ErasedRecordFields.tla) ([ErasedRecordFields.cfg](ErasedRecordFields.cfg))
and [ErasedNestedRecordFields.tla](ErasedNestedRecordFields.tla)
([ErasedNestedRecordFields.cfg](ErasedNestedRecordFields.cfg)) exercise
`ErasureCertificate.lean` (`ErasureRule.RecordModel`, `GeneratedErasure`) over
flat and multi-level nested fixed-schema records across `Record`, `:>`, `@@`
(including shadowed updates), multi-step `EXCEPT`, nested `@`, `IF`, total
`CASE ... [] OTHER`, and `DOMAIN` checks at interior schema paths:

- `ErasedRecordFields.tla` erases `rec.pc` and `rec.trace`, reducing 51
  generated / 22 distinct states (`-tlc`) to 22 / 9.
- `ErasedNestedRecordFields.tla` erases depth-3 `rec.cfg.dbg.tag`, depth-2
  `rec.cfg.trace`, and depth-1 `rec.note`, reducing 47 generated / 20 distinct
  states (`-tlc`) to 15 / 6 while retaining full concrete nested records for
  counterexample and deadlock traces.
- [ErasedRecordFieldsSym.tla](ErasedRecordFieldsSym.tla)
  ([ErasedRecordFieldsSym.cfg](ErasedRecordFieldsSym.cfg)) composes fixed-record
  leaf erasure (`meta.pc`, `meta.step`) with `Permutations(Server)` under
  `ErasedEquivCertificate.lean` (`GeneratedErasedEquivSymmetry`), reducing 160
  generated / 36 distinct states (`-tlc`) to 111 / 26 under erasure alone and
  38 / 9 when composed with symmetry.
- [ErasedNestedRecordFieldsSym.tla](ErasedNestedRecordFieldsSym.tla)
  ([ErasedNestedRecordFieldsSym.cfg](ErasedNestedRecordFieldsSym.cfg)) composes
  depth-2 nested fixed-record leaf erasure (`meta.cfg.tag`, `meta.note`, with a
  shadowed `@@` update on `meta.cfg`) with `Permutations(Server)` over both
  `ModelValue` and position-typed `Int` scalarsets under
  `ErasedEquivCertificate.lean` (`GeneratedErasedEquivSymmetry`), reducing 37
  generated / 9 distinct states (`-tlc`) to 33 / 8 under erasure alone and
  17 / 4 when composed with symmetry.

```sh
./target/release/tlx check proofs/symmetry/ErasedNestedRecordFields.tla -tlc -interp
./target/release/tlx check proofs/symmetry/ErasedNestedRecordFields.tla -optimize -noautosymmetry -interp
```

`python3 proofs/check_generated.py --lean lean --tlx target/release/tlx --negative`
audits every `GeneratedErasure` `RecordModel` theorem (`schema_well_formed`,
`live_origin_valid`, `live_slot_complete`, `slot_origin_valid`,
`whole_slot_valid`, `dead_slot_complete`, `init_shadowed_ok`,
`step_shadowed_ok`, `schema_invariant`,
`project_reconstruct`, `reconstruct_project_valid`, `extract_reconstruct`,
`live_sibling_reads_original`, `domain_preserved`, `shadowed_init_defined`,
`shadowed_step_defined`, `raw_optimization_correct`, `project_equivariant`,
`reduced_automorphism_of_concrete`) and requires Lean to reject dropped live
fields in `projectFields`, removed concrete/reduced transitions, swapped live or
dead sibling paths, and deleted or foreign-guard-substituted shadowed
obligations (with every `some` intact).

## Erasure followed by symmetry

[Erased.tla](Erased.tla) keeps two unobserved snapshots of a keyed map. Snapshots can
copy each other, save the old map or reset to literals. They can contain moved keys,
so they must be erased before the retained map chooses its orbit representative.
With [Erased.cfg](Erased.cfg), TLC and compatibility-mode tlx find 2,796 generated /
811 distinct states. Erasure alone gives 109 / 27; composition gives 41 / 10:

```sh
./target/release/tlx check proofs/symmetry/Erased.tla -tlc -interp
./target/release/tlx check proofs/symmetry/Erased.tla -optimize -noautosymmetry -interp
TLX_PARANOID=1 TLX_SYMMETRY_PARANOID=1 ./target/release/tlx check proofs/symmetry/Erased.tla -optimize -compile
```

The combined generated certificate (`ErasedEquivCertificate.lean`,
`GeneratedErasedEquivSymmetry`) includes the full source initialization, the
actual hidden transfers, the inductive `RecordSchema` and path-bijection tables
connected to the lowered `EquivRule` init/step branches (`partial_var_left`,
`partial_var_right`, `init_matches_schema`, `step_matches_schema`), kernel-checked
guarded shadowed-term obligations (`init_shadowed_ok`, `step_shadowed_ok`,
`shadowed_init_defined`, `shadowed_step_defined`), and the retained
equivariant model with one common branch choice. Its intermediate erasure and
final orbit certificates describe the same model. Twenty-seven theorem audits
cover the record-split tables and identities, guarded shadowed obligations, both
certificates, safety, stuttering, concrete counterexamples, deadlocks and formal
orbit-key equivalence.
Negative mutations reject broken key/value renaming, non-extensional cardinality,
dropped live fields in `projectFields`, missing quotient initialization/successors,
removed concrete hidden initialization/successors, swapped live/dead sibling paths
(including swapping live and dead sibling keys consistently across all schema tables
against the lowered `EquivRule` branches), deleted or foreign-guard-substituted
shadowed obligations, and changed reduced observations. Runtime tests retain
concrete snapshot values in failing and deadlocking traces across execution tiers.

[ErasedMultiKey.tla](ErasedMultiKey.tla) ([ErasedMultiKey.cfg](ErasedMultiKey.cfg))
further exercises `ErasedEquivCertificate.lean` (`GeneratedErasedEquivSymmetry`) on
multi-key structures. Its retained state
holds a set of two-key message records (`msgs`) and a bounded sequence of two-key
records (`log`), while three unobserved structured variables (`audit`, `lastAction`,
and `stats`) are updated with total set-union, record-literal, and function `EXCEPT`
expressions. Compatibility mode explores 136 distinct states; standalone erasure
(`GeneratedErasure`) reduces this to 100 distinct states; composed erasure +
equivariant symmetry (`GeneratedErasedEquivSymmetry`) reduces it to 19 distinct
states across all execution tiers while preserving concrete `audit`, `lastAction`,
and `stats` values in counterexample and deadlock traces:

```sh
./target/release/tlx check proofs/symmetry/ErasedMultiKey.tla -tlc -interp
./target/release/tlx check proofs/symmetry/ErasedMultiKey.tla -optimize -noautosymmetry -interp
TLX_PARANOID=1 TLX_SYMMETRY_PARANOID=1 ./target/release/tlx check proofs/symmetry/ErasedMultiKey.tla -optimize -compile
```

The installed projection must be the exact retained-variable tuple (or a sequential
`DerivedState -> Erasure -> PhaseField` projection certified via `GeneratedSequentialSymmetry`;
see [proofs/derived/README.md](../derived/README.md)). Unknown,
partial, overflowing, primed-RHS, or multi-binding hidden updates, reads of omitted
variables, unsupported symmetry shapes and other projection kinds refuse
composition. A declared tuple `VIEW` over distinct state variables uses the same gate: a
full-retention tuple keeps the TLC fingerprint under the plain certificate (and unblocks
projections and symmetry identically to no `VIEW`), and a tuple that omits
certified-erasable variables composes erasure with the orbit quotient (see the `TupleView`
examples above); active declared `.cfg` `SYMMETRY` composes with certified sequential
projections (and empty declared `SYMMETRY` does not block reductions), while non-bijective user
`VIEW`s under an active declared `SYMMETRY` retain the TLC path. Source
lowering, domain/totality inference (`sym_totality`), independent semantic leaves,
group closure and runtime projection/canonicalization remain trusted.

## `.cfg` definition overrides

[Override.tla](Override.tla) ([Override.cfg](Override.cfg)) is an unchanged wrapper
model whose configuration replaces the pure operators `Ok <- Bound` and
`B <- Le` plus the builtin definition `Nat <- SmallNat`. The certified lowering
follows the replacement bodies (the shadowed `Ok == v < 2` would stop at 2; the
configured `Bound == v <= 2` reaches 3), so `-tlc` and `-optimize` agree on 145
generated / 64 distinct states while `tag` is erased, and automatic symmetry reduces
the same model to 46 / 20.

Every applied use site is recorded as an alpha-canonical `defSubstAppliedCanonical` expansion
cross-checked against an independent `.cfg` re-derivation (`defSubstDeclared`). Lean checks
declared-vs-applied agreement (`def_subst_bindings_match`), lifts the ordinary and constrained
certificates via `const_subst_certificate` / `const_subst_constrained_certificate`
(`def_subst_sound` / `def_subst_constrained_sound`), and bundles them in
`certificate_with_overrides`. A declaration that mismatches what the lowering applied, a cyclic
or recursive replacement target, or an unsupported module-scoped/impure/arity-changing override
refuses certification.

```sh
./target/release/tlx check proofs/symmetry/Override.tla -config proofs/symmetry/Override.cfg -tlc
./target/release/tlx check proofs/symmetry/Override.tla -config proofs/symmetry/Override.cfg -optimize -noautosymmetry
./target/release/tlx check proofs/symmetry/Override.tla -config proofs/symmetry/Override.cfg
```

`python3 proofs/check_generated.py --lean lean --tlx target/release/tlx --negative`
audits the override tables and requires mutations of the declared expansion, the canonical
applied expansion, and the lifting theorem's `hModel` connection to be rejected by Lean.
