# Well-founded tau-confluence action prioritization

`StagedPipeline.tla` models three workers that each perform a local deterministic staging step
(`Prep(w)`: `pc[w] = "prep" -> "ready"`) before committing to shared state (`Commit(w)`).
Because `Prep(w)` reads and writes only `pc[w]`, preserves `TypeOK` and `Safety`, commutes with
every other worker's actions (disjoint slots) and with `Drain(w)`/`Commit(w)` (mutually exclusive
leading phase guards), and strictly decreases a finite phase rank (`"prep" -> "ready"`),
`tlx check -optimize` certifies `Prep(w)` as a prioritized tau action:

```sh
target/release/tlx check proofs/confluence/StagedPipeline.tla -interp -optimize -noautosymmetry
```

On `StagedPipeline.tla`, prioritization certifies both `Prep (x3)` and `Drain (x3)` via `NatRange`
mutual exclusion (`quota[w] > 0` vs `quota[w] = 0`) and a composite measure, reducing 577 generated
/ 192 distinct states to 43 generated / 36 distinct states identically across `-interp` and
`-compile` (`TLX_PARANOID=1`).

`ConstrainedDrain.tla` exercises constrained safety (`ConstrainedSystem State`) and a two-tier
composite lexicographic natural measure `(phase, |pending|)`: `Advance(w)` moves `pc[w]` from
`"prep"` to `"drain"` while refilling `pending[w] = Items` (Tier 0), `Drain(w)` drains one item from
`pending[w]` via `pending[w] \ {x}` (Tier 1, mutually exclusive with `Commit(w)` on
`pending[w] /= {}` vs `pending[w] = {}`), and the configuration attaches a state `CONSTRAINT`
(`StateCon`), an `INIT`-scoped `PROPERTY` (`InitProp`), and a diamond-invariant `[][A]_sub` action
property (`MonotoneShared`):

```sh
target/release/tlx check proofs/confluence/ConstrainedDrain.tla -interp -optimize -noautosymmetry
```

On `ConstrainedDrain.tla`, prioritization certifies both `Advance (x2)` and `Drain (x2)`, reducing
117 generated / 63 distinct states to 23 generated / 21 distinct states identically across `-interp`
and `-compile` (`TLX_PARANOID=1`). Verify the generated certificate and its negative soundness
mutations explicitly:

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

- **Proved by Lean (`ConfluenceCertificate.lean`):** over `System State` and `ConstrainedSystem State`
  (`Rules.lean`), kernel-checked (`by decide`) finite tables discharge `guardReadsOk`,
  `tauNatConsistent`, `tauSetConsistent`, `allCommute` (phase or `NatRange` nat/set-cardinality
  mutual exclusion, or disjoint slot footprints across every `(tau, action)` pair),
  `allMeasureDecrease` (well-founded `LexTuple` composite measure over finite phase ranks,
  direct/bounded natural counters, and proved-finite `FinSet.card` cardinalities),
  `allObsPreserved`, `allConsPreserved` (constraint views plus monotone upper bounds on nat/set
  slots), and `allActObsPreserved` (diamond-invariant `[][A]_sub` views), proving
  `confluence_safety_iff`, `confluence_specification_iff`, `confluence_counterexample_lifts`,
  `confluence_deadlock_iff`, and (when constrained) `constrained_confluence_safety_iff`,
  `constrained_confluence_init_counterexample_lifts`,
  `constrained_confluence_step_counterexample_lifts`, and `constrained_confluence_deadlock_iff`.
- **Refusals:** `ACTION_CONSTRAINT`, diamond-sensitive `[][A]_sub` properties, constraint-dropping
  `tau` steps, temporal/liveness properties, `VIEW`, `SYMMETRY`, `ALIAS`, `POSTCONDITION`,
  `_POSSIBLE`, `-tlc`, nondeterministic `tau` candidates, cyclic `tau` measures,
  invariant-distinguishing `tau` transitions, non-total constrained observations, and sibling actions
  whose mutex guard follows a potentially-erroring conjunct.
- **TCB:** Rust HIR lowering (`phase/confluence/`), domain and inductive non-negativity / finite-set
  inference, `sym_totality` observation totality checks, leading short-circuiting guard extraction
  (preserving TLC evaluation errors), runtime action reordering and early break across `-interp`,
  `-compile`, and value-store GC loops (with debug/`TLX_PARANOID=1` admission assertions on certified
  `tau` successors), and offline Lean execution.
