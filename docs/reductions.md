# Reductions and search modes beyond TLC

This page documents the automatic-symmetry candidate analysis and the general search
contract. Automatic application requires a compiler-generated Lean certificate
connected to the reduction (`EquivSymCertificate`,
`ChooseSymCertificate`, or the constant-hypergraph `SubgroupSymCertificate`); unproved reduction
algorithms are not kept in the codebase.
[optimization.md](optimization.md#proof-coverage) owns the current certificate inventory
and enabled default-mode/opt-in state projections. [compat.md](compat.md) owns compatibility,
[usage.md](usage.md) owns user behavior, and [configuration.md](configuration.md) owns options.

## 1. Modes and the guarantee contract

### 1.1 Guarantee symbols

A reduction is described by which of these it keeps, and the same vocabulary is what `-stats json`
reports in `preserved` (§3) and what [scripts/contract.py](../scripts/contract.py) consumes to decide
which fields may be compared with a TLC oracle:

| Symbol | Meaning |
|---|---|
| **V-safe** | invariant, action-property, deadlock, ASSUME and POSTCONDITION verdicts and violated names equal the `-tlc` run |
| **V-live** | temporal-property verdicts equal, and every reported property is violated by the reported lasso |
| **CEX** | every counterexample is a genuine behavior of the spec: each step a successor under `Next`, the initial state in `Init`, the final state or lasso really violating the property |
| **N-dist**, **N-gen** | the distinct and the generated counts equal `-tlc`'s |
| **D** | the search depth equals `-tlc`'s |
| **L** | a safety counterexample has the BFS-shortest length |
| **Complete** | "no violation found" means none exists, up to the usual fingerprint caveat |

### 1.2 What the default mode may use

The default mode (no `-tlc`) is the fastest **sound** checking; `-tlc` is the parity contract of
[compat.md](compat.md) section 0. A technique may run without a flag only if it keeps V-safe, V-live (when
liveness is checked), CEX and Complete, and only if it applies without trusting an unchecked claim: a
technique that rests on an unproven assumption or gives up exhaustiveness needs its own flag, which
does not exist yet (§5). A user's own `SYMMETRY` declaration is not such a claim — TLC trusts it too.

Two further requirements come with "no surprise". The default must not be slower than `-tlc` beyond
the cost of its own analysis, and it must not change side effects a spec can observe: a spec whose
behavior depends on run-time statistics or registers (`TLCGet` of statistics, `TLCSet`/`TLCGet`
registers, `RandomElement` at state level, IO) is not reduced, with a one-line note.

### 1.3 Classes

- **Class A, default-eligible.** Sound, exhaustive, machine-integer-preserving, and proven to
  apply with a connected Lean certificate. Certified automatic symmetry (`-noautosymmetry`) and
  Class-A state reductions (`derived-state-projection` via `DerivedStateCertificate.lean` for
  state-dependent compound/heap-allocated derived coordinates, `unobserved-state-projection` for
  safety and temporal checking, merge-witnessed `phase-field-projection`, their sequential
  composition `sequential-state-projection`, merge-witnessed `message-count-projection`
  via `MessageCountCertificate.lean` / `MessageCountSymCertificate.lean` for safety, constrained
  safety, and `WF`/`SF` fair temporal liveness, statically `i32`-bounded
  `threshold-counter-projection`, and `tau-confluence-prioritization`, disabled independently with
  `-noproject`) are enabled in the default mode; projections compose with automatic or active
  declared `.cfg` symmetry when certified (`GeneratedSequentialSymmetry`, `FieldSymCertificate`,
  `ErasedEquivCertificate`, `ThresholdSymCertificate`, `MessageCountSymCertificate`) and otherwise
  race against automatic symmetry on a bounded probe so they never displace a stronger certified
  symmetry (while an empty declared `.cfg` `SYMMETRY` does not block projections or automatic
  symmetry). Mathematical-integer overflow-eliminating reductions,
  heavier structural projections, orthogonal guard-based stubborn-set and BFS sleep-set
  partial-order reduction (`stubborn-por`, `StubbornPorCertificate.lean`, which prunes commutative
  interleavings via `tlx_runtime::TransitionPor` + the parallel GSEA Open/Closed cycle proviso
  while preserving **V-safe**, genuine concrete **CEX**, deadlock verdicts, and **Complete** for
  unconstrained and constrained safety checks, composing orthogonally with certified symmetry and
  certified state projections), and orthogonal zero-regress sweep-line progress measures
  (`sweep-line-progress`, `SweepLineCertificate.lean`, which evict closed lower strata from the
  fingerprint set while preserving **V-safe**, genuine concrete **CEX** — not necessarily shortest
  or the same first violation as plain BFS — and **Complete** for safety checks, preserving the
  underlying graph's completed distinct/generated counts — matching **N-dist** and **N-gen** on
  completed runs without quotienting, or the active symmetry/projection quotient's completed counts
  when composed, while early stops may differ when safe forward-stratum successors remain staged)
  remain opt-in under `-optimize` (disabled by `-noproject`).
- **Class B, explicit.** Gives up exhaustiveness, or rests on an unproven assumption. It needs a
  flag that names what is given up, and a "no violation found" result is labelled incomplete. No
  class B technique is implemented, so no such flag exists today (§5).
- **Class C, diagnostic.** Changes no result — a suggestion or an estimate. The symmetry analysis
  reports its suggestion in every mode, `-tlc` included, because it changes nothing.

## 2. Automatic symmetry

A CONSTANT whose cfg value is a set of model values, opaque strings, or sort-separated
position-typed `Int` scalarset keys names interchangeable identities in many specs, yet users
either forget to declare `SYMMETRY` or cannot declare it in a
`.cfg` file (TLC's `.cfg` `SYMMETRY` permits model values only; see [compat.md](compat.md)). tlx
looks for those sets, screens candidates statically, and applies disjoint products of full groups
only when a connected Lean certificate (`EquivSymCertificate` or
`ChooseSymCertificate`) proves the reduction. Opaque `String` scalarsets are certified across the
full symmetry certificate suite (`EquivSymCertificate`, `ChooseSymCertificate`,
and composed projection+symmetry certificates `ErasedEquivCertificate`,
`FieldSymCertificate`, `ThresholdSymCertificate`, and `MessageCountSymCertificate`) in default mode, enforcing strict
disjointness from unmoved string literals and record field names. Sort-separated position-typed
`Int` scalarsets (`Key == {1, 2, 3}`) are certified across `EquivSymCertificate`,
`SubgroupSymCertificate`, `TemporalSymCertificate`, `PartialTemporalSymCertificate`, and the
composed projection+symmetry certificates (`ErasedEquivCertificate`, `FieldSymCertificate`,
`ThresholdSymCertificate`, and `MessageCountSymCertificate`) via a position-directed `ScalarsetLayout`
(`crates/tlx-value/src/scalarset.rs`): only `Value::Int` positions the layout marks as `IntKey`
permute, and every other integer is left strictly untouched. When the colored constant hypergraph
admits a constant-stabilizing subgroup, `SubgroupSymCertificate` additionally covers coupled
multi-sort mappings and cyclic/dihedral ring automorphisms (order at most 720, universe at most 24
moved `ModelValue`, opaque `String`, and position-typed `Int` atoms). `-tlc` preserves verbatim
`.cfg` `ModelValue`-only `SYMMETRY` compatibility and suggests `run without -tlc` without emitting an
invalid `.cfg` `SYMMETRY` declaration. The reduction itself explores one representative per orbit,
and the counts of a reduced run are the counts of the quotient.

### 2.1 Candidates

A candidate is a cfg-bound CONSTANT (or `<-`-substituted constant definition) whose value is a
homogeneous set of at least two model values of one model-value type, at least two strings, or a
sort-separated position-typed `Int` scalarset the checked parts read at positions the scalarset
analysis marks, and that is not already covered by a declared `SYMMETRY`. Same-named model values
and strings are tracked by typed atom kind (`ModelValue` vs. `Str`) and never cross-contaminate;
`Int` keys are tracked as position-typed atoms and never permute where the layout does not prove
the position holds the scalarset. If another
constant's value or a string literal mentions some elements individually (`Leader = r1`,
`Quorums = {{a1, a2}, ...}`, or `"k1"`), only the permutations that fix those values are allowed,
so the candidate group is the product of `Permutations` over the classes of elements that every
other constant value treats alike. The analysis takes the subgroup generated by the transpositions
it admits; transpositions do not generate every automorphism of a graph, so the rest is reported
as not detected. Separately, the colored constant hypergraph `Aut(C)` is searched for
constant-stabilizing subgroups of bounded order (720) and universe (24) — the coupled multi-sort and
ring patterns `SubgroupSymCertificate` certifies.

### 2.2 The static proof

The proof (`tlx-eval/src/model/autosym/`) is an abstract interpretation of the specification over
*shapes*, not a bounded test. It records, for every expression position, which set elements a value
can be derived from (a mask per shape), which effects the specification performs, and which constant
values (atoms) it reads. A set is proven when no *breaker* applies to its elements and every atom the
specification reads is fixed by the permutation.

Breakers reject the set and report the location: `SetToSeq`, `SetMax`/`SetMin`, `ToString` and the
JSON/FP writers, `CausalOrder`, `ChiSquare`, `TLCModelValue`, the `RandomElement` family, IO and
serialization, a constant whose value is unknown or unrepresentable, and `CHOOSE` outside the
choice-irrelevant forms below. For opaque `String` candidates, record field names colliding with a
candidate element (in record literals, record sets, field access, `EXCEPT`, and constant records),
string-synthesizing operations (`\o`, `Tail`, `SubSeq`, `ReplaceAllSubSeqs` on any scalar/widened
operand, plus `ToString`/`ToJson*` unconditionally), and string-inspecting operations (`Len`,
`Atoi`, `<`/`<=`/`>`/`>=`, and scalar indexing `s[i]` on a candidate string) also break the set
while leaving `Seq(K)` sequence operations intact. Within the scalarset pass (`tlx-eval/src/model/autosym/analyze/choices.rs`),
`CHOOSE` is admitted directly when its predicate syntactically forces a unique witness (`x = e` or
`Q(x) /\ \A y \in S : Q(y) => y = x`) or drives a commutative-associative recursive set fold (`+`,
`*`, `\cup`, `\cap`). When another `CHOOSE` over a candidate's elements rejects the set and no
non-`CHOOSE` breaker applies, `autosym::analyze` records the atom-partitioned candidate group in
`choose_verdict`. Before suggesting or applying symmetry (`crates/tlx-cli/src/autosym.rs`),
`tlx` promotes `choose_verdict` candidates when a connected `ChooseSymCertificate` proves
every `CHOOSE` in the model choice-irrelevant — covering unique-witness key selections (including
inductively proved at-most-one active key in a key set or Boolean flag map), projected
uniform/constant-value selections, and commutative-associative recursive `CHOOSE` integer set-sum
folds (`chooseFoldAdd`) — or when `FreshAllocSymCertificate` proves orbit
simulation for an injective-memo fresh-slot allocator `CHOOSE` (optionally coupled with `Aut(C)`
subgroups and an inductively reconstructible omitting tuple `VIEW`, enabled in default mode when
the resulting group is factorized, semi-factorized `H x prod Sym(K_g)` with `|H| <= 16`, or small
explicit `|G| <= 16`, and unconditionally under `-optimize`) — while preserving
empty-witness `CHOOSE` errors; uncertified `CHOOSE`
forms remain rejected at their source span. Effects — `Print`/`PrintT`, `TLCGet`/`TLCSet`,
`JavaTime`, `Trace`, IO and JSON — do not break the proof by themselves but rule out any
count-changing reduction for that specification. The proof covers safety checking only: initial
states, successors, invariants, constraints, action constraints, action properties and deadlock.

The analysis is bounded, and a bound is not a proof of the contrary: it stops at shape depth 6, 256
frames, 4,000,000 steps and 12 passes, analyzes at most 64 candidates, and marks itself *incomplete*
when a bound is reached, in which case nothing is applied.

### 2.3 The bounded cross-check

Before a certified group is applied, `crates/tlx-cli/src/autosym.rs` runs `symcheck::check_perms`
on the **unreduced** system over the selected group's adjacent-transposition generators using
`symcheck::Bounds::default()` (at most 1,000 states, depth 10, 100 permutations and 10,000 edges)
plus a **20 ms wall-clock budget** (`time: Some(Duration::from_millis(20))`), reported under
`-stats` as `auto symmetry cross-check`. On each visited state it compares `Init` membership,
invariants, `VIEW` commutation, state constraints, successor sets in both directions, action
constraints and action properties. A violation witness (`Ok` with `witness`) on a group that was
*proven* and certified is an internal error and exits 101, because the certificate and the bounded
check disagree. An evaluation or resource-limit error (`Err`) during `check_perms` refuses automatic
symmetry (`not applied: cross-check failed (...)` under `-stats`) and leaves the run unreduced.

When competing proven factors do not all fit in the selected product, a single bounded probe over
admitted states (filtered by state and action constraints) tests every competing factor on the same
state sample. A certified factor that fixes every admitted state the probe reaches reduces nothing,
yet its larger order can keep a smaller productive factor out of the selected product. When an
unselected proven factor is observed to move admitted states, the inert selected factor is left out
and the next product is certified (`-stats` reports `not applied (its permutations fix every
admitted state the bounded probe reached, and it would displace a productive group)`). The
equivariance cross-check still runs over raw edges so constraint mismatches remain detectable. This
movement probe is bounded evidence, not a proof; not applying a proven symmetry is always sound, and
when every factor appears inert the largest product is kept.

A product larger than 5,040 elements (or with a factor above seven model values, opaque strings, or `Int` scalarset keys) is not applied:
the certificate emitters bound their parametric Lean obligations there (`AUTOSYM_MAX_ORDER`), and the
candidate search enumerates disjoint products up to that order. A constant-hypergraph subgroup is bounded
separately at order 720 over a universe of at most 24 moved atoms (`SUBGROUP_MAX_ORDER`,
`SUBGROUP_MAX_UNIVERSE`). The runtime canonicalizes an applied disjoint
product by partition refinement without enumerating `|G|` permutations
(`crates/tlx-eval/src/model/symmetry/refine.rs`), so the bound is certificate and search cost, not a
per-state permutation cost. Skipped groups are named under `-stats`. In the compiled tier a
declared or automatic group above 720 elements is still fingerprinted on encoded words:
factorized groups of any order use word-level canonicalization
(`crates/tlx-layout/src/permute/factor/mod.rs`, `enc/model/symmetry.rs`), and handle-bearing
`Shape::Ref` slots are compared directly on `StorePin`; only shapes that cannot be ordered on
words or permuted from their layout fall back to
decoding the state and reducing its values in the interpreter. Both paths apply the same certified
group and produce the same fingerprints.

### 2.4 When it is applied

Application happens once, after the model is built and before the search, and only in the default
mode. Under `-tlc` the analysis runs for its suggestion and nothing is applied, so `-tlc` output is
unchanged except for that line. An inferred group is not applied over a state-dependent effect, an
incomplete analysis, or uncertified temporal/VIEW combinations — each reason is reported under
`-stats`. When temporal properties or fairness obligations are checked, default mode applies
automatic symmetry (including disjoint full-product groups, constant-hypergraph subgroups, and
certified `.cfg` `SYMMETRY` supersets) only when a connected Emerson–Sistla temporal certificate
(`TemporalSymCertificate.lean`: `GeneratedTemporalSymmetry` or `GeneratedTemporalSubgroupSymmetry`;
or `PartialTemporalSymCertificate.lean`: `GeneratedPartialTemporalSymmetry` or
`GeneratedPartialTemporalSubgroupSymmetry` when unchecked arithmetic or partial operations require
error-equivariant `PartialEval` semantics)
proves equivariance of every temporal state atom, action atom, and individual `WF`/`SF` obligation
over the plain state or a bijective full-retention tuple `VIEW`. When automatic temporal symmetry
does not apply (including under `-noautosymmetry`), default mode still considers standalone
certified temporal state projections unless `-noproject` or `-tlc` is passed: first memoryless
unobserved-variable erasure (including constant record-domain folding, forward-domain `TypeOK`
discharge, and intra-step primed-scratch erasure) when `ErasedTemporalCertificate.lean`
(`GeneratedErasedTemporal`) kernel-checks fairness subscript preservation (`fairSubPreserved`) and
proves 2-unrolling concrete lasso closure, and otherwise sender-anonymous message-count projection (`MessageCountCertificate.lean`,
`GeneratedMessageCount`, gated by a bounded merge witness in default mode or when action checks are
active) proving LTL equivalence and 2-round periodic concrete lasso lifting (`reduced_lasso_lifts`);
when both message-count projection and full-product temporal symmetry (automatic or declared `.cfg`
`SYMMETRY`) apply, `MessageCountSymCertificate.lean` (`GeneratedMessageCountTemporalSymmetry`)
composes them directly via `OrbitQuotient` and `TemporalSymBridge` with constructive two-stage
`quotient_lasso_lifts`. Non-equivariant properties or per-process
fairness (`WF_vars(Act(p1))` or `\A p \in Proc : WF_vars(Act(p))`) without an eligible standalone
temporal projection, omitting views, and `-tlc` (or `-noautosymmetry -noproject`) stay unreduced. A
declared `.cfg` `SYMMETRY` is handled separately (§2.6). A user `VIEW` does not block the
default-mode group by itself when it is a (possibly nested) tuple of distinct state variables,
where zero-arity variable-group definitions expand recursively: a
full-retention tuple is a bijection on states, so the plain certificate covers the orbit quotient
and the fingerprint stays TLC's `VIEW` of the least orbit state; a tuple that omits variables
composes certified unobserved-variable erasure with the orbit quotient over the exact retained
tuple (safety checks only), and the fingerprint becomes the orbit of the projected value. Computed or duplicated views,
views whose omitted variables a guard, update, bound, or check reads, and non-bijective views
under a declared `SYMMETRY` keep the declared `VIEW` search completely intact and report the refusal under
`-stats` (a full-retention bijective tuple `VIEW` under a declared `SYMMETRY` is eligible for certification in §2.6). Connected certificate
coverage includes state `CONSTRAINT`, `ACTION_CONSTRAINT`, implied-init `PROPERTY`,
`[][A]_sub` action `PROPERTY` conjuncts, equivariant temporal `PROPERTY` and `WF`/`SF` obligations
(via `TemporalSymCertificate.lean`), and eligible single-hop `.cfg` substitutions (emitting
`ConstrainedCertificate` theorems when any constrained check is active), while excluding
`ALIAS`, `POSTCONDITION`, `_POSSIBLE`, overridden/chained substitution targets, module-scoped
top-level `.cfg` section heads, parameterized-instance module-scoped overrides, value-target `<-`
overrides, and doubly-bound/cyclic/recursive/impure/arity-changing overrides (see
[optimization.md](optimization.md#proof-coverage)). A zero-arity non-builtin definition the
configuration assigns a literal (`Def = value` or eligible un-parameterized `Def = [M] value`) is
applied the same way as a `<-` override by the equivariant symmetry, fresh-slot allocator symmetry,
and tau-confluence lowerings: the configured literal is spliced in at every use site and recorded
in the same obligation. State projections, choice-irrelevant symmetry, `stubborn-por`, and
`sweep-line-progress` keep refusing `Def = value` / `Def = [M] value` bindings. A pure,
non-recursive, arity-preserving single-hop definition override (`Timeout <- MCTimeout`, a pure
non-variadic builtin definition, a parameterized `CONSTANT C(_, _) <- Def`, or an eligible
non-section-head module-scoped `Def <- [M] OtherDef` on an un-parameterized instance) is applied by
the certified lowering; any definition, builtin, or constant substitution whose target itself
carries an override fails closed rather than following a chain. Every applied use site is recorded
as its alpha-canonical HIR (`defSubstAppliedCanonical`, qualifying module-scoped sites as `[M]Def`)
and cross-checked against an independent `.cfg` re-derivation (`defSubstDeclared`), with
`def_subst_bindings_match`, `def_subst_sound` / `def_subst_constrained_sound`, and
`certificate_with_overrides` emitted structurally across standalone and composed constrained
certificates alike. Recursive replacement targets stay refused. A `.cfg` set of `k`-subsets over a symmetric group may also mix key-free fixed atoms
(`{{a1, a2, fa1}, {a1, a3, fa1}, {a2, a3, fa1}, {a1, a2, a3}}`): each fixed-atom stratum must be
the exact union of the group's `k`-subsets, and the lowering emits
`{Q \cup F : Q \in SUBSET G, |Q| \in K}` unions, so fixed atoms no longer force a plain
enumeration. Certified unobserved-variable
erasure can compose with certified automatic equivariant symmetry (including disjoint products of
full groups) through `ErasedEquivCertificate`, both for the default-mode and `-optimize`
`unobserved-state-projection` and for a declared tuple `VIEW` that omits certified-erasable
variables ([optimization.md](optimization.md#composing-projection-with-symmetry)); other
projections stay standalone. Mandatory Lean is written before exploration; it is not verified
automatically. `-noautosymmetry` turns the whole reduction off.

`-checksymmetry` (`crates/tlx-cli/src/symcheck.rs`, `crates/tlx-eval/src/model/symcheck.rs`) is the
separate declared-symmetry diagnostic: unlike `autosym`'s 20 ms generator cross-check, it runs an
unreduced breadth-first search in the interpreter with `symcheck::Bounds::default()` (1,000 states,
depth 10, 100 permutations via `-symmetryperms`, 10,000 edges via `-symmetryedges`, and no
wall-clock limit) and reports `No symmetry violation found within bounds (...). This is not a proof
of symmetry.` A successful bounded run is evidence, never a proof, and a run that hits a generator,
edge, or evaluation error (`Err`) prints `Symmetry check incomplete: ...` and exits 2 instead of
claiming either. `-checksymmetry -suggest` runs the same bounded check on every candidate set.

### 2.5 Guarantees

The connected symmetry certificates (`EquivSymCertificate`,
`ChooseSymCertificate`, `SubgroupSymCertificate`, `TemporalSymCertificate`,
`PartialTemporalSymCertificate`, and projection-composed
`ErasedEquivCertificate`, `FieldSymCertificate`, `ThresholdSymCertificate`,
`GeneratedSequentialSymmetry`, `MessageCountSymCertificate`) preserve **V-safe** and **CEX** across state invariants, implied-init
properties, `[][A]_sub` action properties, state and action constraints, and admitted-state
deadlocks; `TemporalSymCertificate`, `PartialTemporalSymCertificate`, `ErasedTemporalCertificate`,
`MessageCountCertificate`, and `MessageCountSymCertificate` additionally preserve **V-live** and concrete lasso **CEX**
across recorded quotient/reduced behavior graphs by lifting and unrolling counterexample cycles
until concrete state closure (up to `MAX_ORBIT_UNROLL = 5,040` for orbit quotients and composed
message-count orbit quotients, and at most 2
cycle traversals for standalone memoryless temporal erasure and sender-anonymous message-count projection).
Initialization, transitions, admitted steps, and action observations correspond from every orbit
representative, and every reduced violation lifts to a concrete witness. Counts and depths
describe the quotient. Uncertified temporal properties or uncertified `.cfg` `SYMMETRY` keep
concrete TLC-compatible liveness checking.

What `"generated-lean"` proves is **per-instance quotient equivalence** (`Certificate before after
project`) for the lowered transition system — not invariant satisfaction of the user's specification
(which BFS still checks) and not formal verification of the Rust implementation. Representative-wide
successor lifting (`∀ s`, not `∃ s`) ensures deduplicating equivalent orbits during BFS cannot drop
transitions or synthesize spurious paths, using only Lean 4's standard axioms. Outside the Lean
proof, soundness relies on Rust's `.tla`-to-Lean lowering, static domain/totality gates
(`sym_totality`) where semantic leaves are modeled as total Lean functions rather than TLC runtime
errors, runtime transposition closure and minimum-key orbit selection (cross-checked within bounds
by `symcheck`), and offline execution of the `lean` kernel (`tlx check` persists the mandatory
`.lean` file before exploration without running `lean`).
[optimization.md](optimization.md#proof-coverage) owns the certificate inventory,
[certificate goal and soundness boundary](optimization.md#certificate-goal-and-soundness-boundary)
owns the shared Lean specification and trust boundary, and
[certified automatic symmetry](optimization.md#certified-keyed-symmetry) details the lowered symmetry
rule IRs.

### 2.6 Declared `SYMMETRY` certification and supersets

A `.cfg` `SYMMETRY` declaration is the user's assertion, and tlx keeps it verbatim under `-tlc` and
`-noautosymmetry`. In the default mode it is also a starting point: when the declared group is already
a disjoint product of full symmetric groups `S_{n_1} x ... x S_{n_k}` over model values (with either
no `VIEW` or a full-retention bijective tuple `VIEW`), tlx runs the same candidate analysis
(§2.1–2.3), adds any proven full groups whose elements the declaration does not move, and certifies
the resulting product — or the declared group itself when no disjoint extra factor fits (or only the
declared group certifies). The certified product must stay within the certificate bounds (two to seven
model values per factor, at most `AUTOSYM_MAX_GROUPS` factors and total order at most 5,040), and one
connected certificate must cover the **whole** installed product — the declared factors included, not
just any added ones. Only then is the certificate installed (letting multi-worker exploration bypass
`Order` representative buffering); the `Optimizations:` line names the certified product.

Every failure fails closed and leaves the declared group intact, without an error: a declaration that
does not factor into full symmetric groups (for example a cyclic or custom subgroup), a declared
product above the certificate bounds, a non-bijective `VIEW`, a state-dependent effect (such as
`PrintT`), or no connected certificate for the declared or combined product (for instance because the
declared group breaks symmetry, or the configuration uses `ALIAS`, `_POSSIBLE`, `POSTCONDITION`, or an
unsupported operation). The reason is recorded under `-stats`. The bounded 20 ms generator cross-check
(§2.3) covers all certified generators; a witness is an internal error (exit 101).

## 3. The labelling contract

Every run not under `-tlc` states which optimizations were active; the exact text, its message code
and the `-stats json` shape are [usage.md](usage.md) sections 6.2–6.3. What matters here is the contract they
implement:

- the `optimizations` array of `-stats json` carries `name`, `scope`, `proof` (`generated-lean` for a certified automatic group), `preserved` (the symbols of §1.1) and `detail` (the group);
- the reduction names itself in the final statistics line (`(symmetry-reduced)`), and the start line
  says the counts refer to the reduced search;
- a `-dump` file of a reduced search says so in its header; a `-dumpTrace` counterexample is
  unchanged, because a counterexample is a genuine behavior in every mode;
- the generated performance report preserves the label per row: `tlx optimizations` carries the
  optimization the recorded samples name, `none` means every recorded sample states an empty list,
  and `unknown` means the record does not state it. The column speaks for the tlx side only - a TLC
  baseline may declare its own `SYMMETRY` - so it does not by itself claim what the other side
  explored.

A reduction does not change any exit code: V-safe means the verdict, and therefore the exit code, is
the parity contract's. [usage.md](usage.md) section 10.3 owns the exit-code table.

## 4. The oracle guard in the test drivers

The numbers of a reduced run must never be compared with a TLC oracle as if they were TLC's, and a
forgotten flag must fail loudly instead of producing a plausible wrong result. `scripts/tlc.py`
records the `Optimizations:` start line, and `contract.compare` refuses a run that used optimizations
unless the caller asked for the default mode; then it compares only the verdict and the fields of
`preserved`. `spectest.py`, `difftest.py` and `tlcsuite.py` pass `-tlc` by default and opt in with
`--default-mode`; the benchmark report refuses to compare counts of a reduced run the same way.
[testing.md](testing.md) owns the tiers these drivers run in.

## 5. Not implemented

Searching the CLI option table and the tree for the spellings of the rest of the design finds none of
them: `-nosleep`, `-nopor`, `-maxlevel`, `-swarm`, `-bitstate`, `-recheck` and `-symmetry trust` are
not options (an unknown option is rejected with exit 2), and there is no bounded search, swarm mode,
bitstate storage or incremental re-check in any crate. (For certified partial-order reductions,
default mode and `-optimize` include Lean-certified well-founded tau-confluence and Lipton
right-mover action prioritization via `ConfluenceCertificate.lean` and
`ConfluenceSymCertificate.lean`, and `-optimize` additionally includes Lean-certified guard-based
stubborn sets and multi-arrival BFS sleep-set partial-order reduction via
`StubbornPorCertificate.lean` and `tlx_runtime::TransitionPor`; `-noproject` disables automatic
default-mode prioritization and `-optimize` POR/sweep-line synthesis, and `-tlc` disables all
reductions; see
[optimization.md](optimization.md#well-founded-tau-confluence-action-prioritization) and
[optimization.md](optimization.md#guard-based-stubborn-sets-and-bfs-sleep-set-por).) The
incomplete-search exit code 4 that a class B technique would use is likewise a proposal: it is unused
by TLC and by tlx, and no code produces it. Bounded search, swarm mode, bitstate storage, and
incremental re-check remain unimplemented proposals outside current documentation.

## 6. Tests

- `crates/tlx-eval/tests/autosym.rs` and its `autosym_families` sibling — one specification per
  proven operation class and per breaker class, asserting the exact rejection and its location.
- `crates/tlx-cli/tests/autosym.rs` and `crates/tlx-cli/tests/temporal_symmetry.rs` — the suggestion under `-tlc`, application in the default mode (safety and certified temporal symmetry),
  `-noautosymmetry`, a violation keeping TLC's trace length, quotient lasso twist-cycle unrolling, asymmetric temporal properties and `PrintT` keeping
  the full search, `-checksymmetry -suggest`, `TLX_AUTOSYM_FORCE` failing closed without a connected
  certificate, certified and uncertified `CHOOSE` cases across tiers, multi-group product selection,
  and the exact `optimizations` JSON with the dump header and the tool message code.
- `crates/tlx-cli/tests/symcheck.rs` — the declared-symmetry diagnostic: each predicate checked
  independently, an inconclusive cutoff never reported as a violation, `VIEW` commutation, and the
  diagnostic forcing the interpreter and one worker under `-compile`.
- `scripts/tests/test_contract.py` — the `optimizations` parse, the empty list for `none applicable`, an
  unknown optimization preserving nothing, and the refusal to compare the counts of a reduced run.
- `scripts/autosym_mutants.py` (with `scripts/tests/test_autosym_mutants.py`) — mutation tests: invariant
  and deadlock mutants derived from the unreduced state graph must be found in the default mode with
  the `-tlc` depth and trace length, and a default run that was not reduced is a failure, not a pass.
