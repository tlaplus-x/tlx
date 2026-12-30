# Well-founded tau-confluence and right-mover action prioritization

`StagedPipeline.tla` models three workers that each perform a local deterministic staging step
(`Prep(w)`: `pc[w] = "prep" -> "ready"`) and countdown (`Drain(w)`: `quota[w] > 0`, `quota'[w] = quota[w] - 1`)
before committing to shared state (`Commit(w)`: `quota[w] = 0`). Because `Prep(w)` and `Drain(w)`
preserve `TypeOK` and `Safety`, commute with every sibling action (disjoint slots or mutually
exclusive leading `guardPhaseAllow` / `guardNatLo` / `guardNatHi` guards), and strictly decrease a
well-founded phase-rank + natural-counter measure, `tlx check -optimize` certifies both `Prep(w)`
and `Drain(w)` as prioritized tau actions:

```sh
target/release/tlx check proofs/confluence/StagedPipeline.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/confluence/StagedPipeline.tla -interp -optimize
```

On `StagedPipeline.tla`, standalone prioritization reduces 577 generated / 192 distinct states to
43 generated / 36 distinct states (`Prep (x3), Drain (x3)`), and composing with automatic
`Permutations(Workers)` (`GeneratedConfluenceSymmetry`) reduces it further to 25 generated / 18
distinct states, identically across `-interp` and `-compile` (`TLX_PARANOID=1`).

## Constrained 2D slots, `SetUnion` right-movers, and declared / `Int` symmetry

`ConstrainedSetClock.tla` (`ConstrainedSetClock.cfg`) combines:

- a state `CONSTRAINT` (`ClockConstraint`, bounded by `clock[p] <= MaxClock` while `Request(p)`
  can still generate un-admitted boundary successors `clock'[p] = MaxClock + 1` checked against
  `ClockBounded`), a reflexive `ACTION_CONSTRAINT` (`StepConstraint`), and a stutter-accepting
  `[][A]_clock` action `PROPERTY` (`StepProp`),
- a 2D channel map `chan[p][q]` flattened via `action_dep::SlotTree` into recursive equivariant
  `VarLayout` leaves,
- deterministic 2D right-mover `DeliverAck(p, q)` updating `ack[p]` via associative-commutative
  `SetUnion` (`@ \cup {q}`), one-sidedly right-commuting with `Enter(p)`'s upward-monotone
  `MonoGuard` (`Proc \subseteq ack[p]`) while preserving the anti-monotone set invariant
  `ack \in [Proc -> SUBSET Proc]`, and
- declared `.cfg` `SYMMETRY Perms` (`Proc = {p1, p2, p3}`) — and, when `Proc` is overridden to an
  integer scalarset such as `{1, 2, 3}` or `{0, 1, 2}` without `.cfg` `SYMMETRY`, automatic
  sort-separated `SymGroupKind::Int` composition (`theorem sorts_valid`).

```sh
target/release/tlx check proofs/confluence/ConstrainedSetClock.tla -interp -optimize
```

On `ConstrainedSetClock.tla`, retaining `CONSTRAINT ClockConstraint`, `ACTION_CONSTRAINT StepConstraint`,
and `PROPERTY StepProp`: plain constrained exploration without `SYMMETRY` (`-tlc` with `SYMMETRY Perms`
removed) visits 5,809 generated / 1,331 distinct states (removing `CONSTRAINT ClockConstraint` as well
visits 39,691 generated / 9,261 distinct states); declared `.cfg` `SYMMETRY Perms` alone
(`-tlc` or `-noproject` on `ConstrainedSetClock.cfg`) visits 1,152 generated / 264 distinct states;
standalone constrained confluence (`-noautosymmetry` with `SYMMETRY Perms` removed) visits 190
generated / 135 distinct states; and joint declared `SYMMETRY` × constrained 2D + `SetUnion`
confluence (`-optimize` or default mode on `ConstrainedSetClock.cfg`) visits
**55 generated / 34 distinct states** (`DeliverAck (x9), Enter (x3)`,
`composed with symmetry Permutations(Proc)`), matching identically across `-interp`, `-compile`
(`TLX_PARANOID=1`, 1 and 4 workers), and `SymGroupKind::Int` scalarset configs. Verify any
generated certificate and its negative soundness mutations explicitly:

```sh
python3 proofs/check_generated.py --lean /path/to/lean --negative /printed/path/Optimization.lean
```

## External specification benchmark

On unchanged upstream `tlaplus/Examples` specification `specifications/SlushProtocol/Slush.tla`
with upstream `SlushSmall.cfg` (unconstrained safety, `INVARIANT TypeInvariant`, `NoColor = NoColor`,
`NoMessage = NoMessage`), default `tlx check` reports `Optimizations: none applicable`. With
`-optimize`, `tlx` certifies `tau-confluence-prioritization (ExecuteSlushLoop (x3))` via
`ConfluenceCertificate.lean` (`GeneratedConfluence`, including `.cfg` value-override obligations):

```sh
target/release/tlx check third_party/Examples/specifications/SlushProtocol/Slush.tla \
  -config third_party/Examples/specifications/SlushProtocol/SlushSmall.cfg \
  -workers 1 [-compile | -interp -noautosymmetry] [-optimize]
```

Release binary, `-workers 1`, 1 discarded warmup per arm + interleaved A/B pairs (5 pairs `-compile`,
3 pairs `-interp`), end-to-end including analysis, Lean emission, and JIT compilation:

| Mode | Baseline (`none applicable`) | `-optimize` (`ExecuteSlushLoop (x3)`) | Speedup |
| --- | ---: | ---: | ---: |
| `-compile` | 1,621,541 gen / 274,678 distinct, median 1.406 s (1.324–1.434 s) | 1,026,459 gen / 255,302 distinct, median 0.979 s (0.943–1.041 s) | **1.44x** |
| `-interp` | 1,621,541 gen / 274,678 distinct, median 8.771 s (8.731–9.314 s) | 1,026,459 gen / 255,302 distinct, median 5.759 s (5.733–6.199 s) | **1.52x** |

Both `-interp` and `-compile` under `TLX_PARANOID=1` produce identical reduced counts and pass
`TypeInvariant` with zero errors. The generated `SlushSmall` Lean certificate verifies cleanly under
`lean -t0 -DwarningAsError=true` using only `[propext, Classical.choice, Quot.sound]`.

## Scope and Trusted Computing Base (TCB)

- **Proved by Lean (`ConfluenceCertificate.lean` and `ConfluenceSymCertificate.lean`):**
  over both `System State` and `ConstrainedSystem State` (`Rules.lean`), kernel-checked
  (`by decide`) finite tables discharge `guardReadsOk`, `tauNatConsistent`, `allCommute`
  (generalized `guardPhaseAllow` / `guardNatLo` / `guardNatHi` mutex, disjoint multi-dimensional
  Phase/Data/Nat/Set slot footprints, or one-sided right-mover `SetUnion` writes against
  upward-monotone `MonoGuard` / `SymMonoGuard` set reads and hoisted non-tau existential witnesses),
  `allMeasureDecrease` (well-founded sum of finite phase ranks and direct/bounded natural slot
  measures), `allObsPreserved` (including backward-preserved `antiMonoObsSet` set invariants),
  `allConsPreserved`, `allActConsPreserved`, `allActSafePreserved`, and (for `SymGroupKind::Int`
  composition) `sorts_valid` (`checkConfluenceSymModelSorts`), proving `confluence_safety_iff`,
  `confluence_specification_iff`, `confluence_counterexample_lifts`, `confluence_deadlock_iff`,
  `constrained_optimization_correct`, `constrained_init_counterexample_lifts`,
  `constrained_step_counterexample_lifts`, `admitted_deadlock_preserved`, and
  `symmetry_constrained_certificate`.
- **Refusals:** non-reflexive `ACTION_CONSTRAINT` or `AngleAction` (`<<A>>_v`), temporal/liveness
  properties, non-identity `VIEW`, `ALIAS`, `POSTCONDITION`, `_POSSIBLE`, `-tlc`, nondeterministic
  tau candidates, cyclic tau measures, tau steps crossing `CONSTRAINT` or distinguishing checked
  invariants/action constraints/action properties, non-monotone sibling reads of `SetUnion` slots,
  sibling mutex guards following a potentially-erroring conjunct, and uncertified declared `.cfg`
  `SYMMETRY` (reverts cleanly to verbatim declared search).
- **TCB:** Rust HIR lowering (`phase/action_dep/` and `phase/confluence/`), domain and inductive
  non-negativity inference, leading short-circuiting guard extraction (preserving TLC evaluation
  errors), runtime action reordering and early break across `-interp`, `-compile`, and value-store
  GC loops, and offline Lean execution.
