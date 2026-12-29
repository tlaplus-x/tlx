# Zero-regress sweep-line progress measures

`MonotoneConsensus.tla` models a multi-node consensus state with per-node durable records
`durableState[i].currentTerm` (monotonically bumped by `BumpTerm(i)` and `UpdateTerm(i)`), an
append-only message set `msgs`, a monotone `reconfigCount` counter incremented by `Reconfig`, and a
per-node `volatileTerm` incremented by `Speculate(i)` and reset back to
`durableState[i].currentTerm` by `Restart(i)`. Because `durableState[*].currentTerm`, `msgs`, and
`reconfigCount` never decrease and their sum is invariant under `Permutations(Nodes)` while
non-monotone `volatileTerm` is excluded from the measure (yet retained in the residual state
`DCount`), `tlx check -optimize` certifies the `G`-invariant zero-regress progress measure
`Ψ(s) = sum(durableState[*].currentTerm) + |msgs| + reconfigCount` via `SweepLineCertificate.lean`:

```sh
target/release/tlx check proofs/sweepline/MonotoneConsensus.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/sweepline/MonotoneConsensus.tla -interp -optimize
```

`MonotoneBag.tla` models a bag/function `ledger` updated with `BagCup` (`(+)`) alongside a monotone
`epoch` counter (`AddKey(k)`), certifying `Ψ(s) = |DOMAIN ledger| + epoch` while retaining bag
multiplicities in the residual state (`DCount = 1`):

```sh
target/release/tlx check proofs/sweepline/MonotoneBag.tla -interp -optimize -noautosymmetry
```

On completed searches over the same underlying graph, sweep-line evicts closed strata from `FpSet`
at each progress barrier while preserving exact safety verdicts (`V-safe`) and completed distinct
and generated counts identically across `-interp` and `-compile` (`TLX_PARANOID=1`): without
symmetry (`-noautosymmetry`) those completed counts equal `-tlc`, while with automatic symmetry
enabled (`Permutations(Nodes)` on `MonotoneConsensus.tla`) `sweep-line-progress` composes
orthogonally and preserves the completed symmetry quotient's counts (symmetry itself merges orbits
such as bumping different nodes). On early stops due to a violation, sweep-line reports a genuine
concrete counterexample (`CEX`, which need not be BFS-shortest or the same first violation as plain
BFS, and safe forward-stratum successors staged before the violation are not yet counted in
`distinct` until their stratum opens). When `sweep-line-progress` composes orthogonally with a
primary reduction (such as automatic symmetry or `phase-field-projection`), stage 0 writes
`<hash>/Optimization.lean` and stage 1 writes `<hash>/1_sweep-line-progress.lean` in the same
content-addressed bundle directory. Verify any generated certificate and its negative soundness
mutations explicitly:

```sh
python3 proofs/check_generated.py --lean /path/to/lean --negative /printed/path/Optimization.lean
```

## Scope and Trusted Computing Base (TCB)

- **Proved by Lean (`SweepLineCertificate.lean`):** proves transition monotonicity, reachability
  no-regress, closed-stratum unreachability, symmetry orbit invariance, and identity safety /
  counterexample / deadlock preservation over `System` and `ConstrainedSystem` while retaining
  unselected residual state (`DCount`, such as `volatileTerm` in `MonotoneConsensus.tla` and bag
  multiplicities in `MonotoneBag.tla`).
- **Full pass contract:** see
  [docs/optimization.md](../../docs/optimization.md#zero-regress-sweep-line-progress-measures) for
  the canonical list of supported components, multi-strata probe bounds, whole-run refusals
  (including `-tlc` and `-noproject`), and trusted lowering/runtime layers.
