# Guard-based stubborn sets and BFS sleep-set partial-order reduction

`DiskDiamond.tla` models a multi-process, multi-disk protocol over a two-dimensional
function `disk[d][p]`, per-process control state `pc[p]`, and observed decision map
`output[p]`. Actions `WriteDisk(p, d)` and `ReadDisk(p, d)` of distinct processes
touch disjoint `disk[d][p]` and `pc[p]` slots and do not modify `output` (so they
are invisible to `Agreement`). Under `-optimize`, `tlx check` certifies pairwise
independence, NES enabling sets, visibility masks, and orbit equivariance via
`StubbornPorCertificate.lean` (`GeneratedStubbornPor`), reducing both generated
transitions and intermediate distinct states via guard-based stubborn sets, the
parallel GSEA Open/Closed cycle proviso, and multi-arrival BFS sleep sets:

```sh
target/release/tlx check proofs/por/DiskDiamond.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/por/DiskDiamond.tla -interp -optimize
```

`MsgDiamond.tla` models a staged message-passing diamond over an append-only set
`msgs` where `Prepare(p)` and `Skip(p)` perform local per-process steps before
`Send1a(p)` and `Send2a(p)` append tagged records (`msgs' = msgs \cup {...}`) and
`Recv2a(p)` guards on `\E m \in msgs : m.type = "2a"`. Local steps enable strict
stubborn-set pruning across distinct processes, pure `SetUnion` appends commute
without reading `msgs`, and `SetHasTag` NES analysis excludes `Send1a` from
`Recv2a`'s enabling set:

```sh
target/release/tlx check proofs/por/MsgDiamond.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/por/MsgDiamond.tla -interp -optimize
```

When `stubborn-por` composes orthogonally with a certified symmetry or state
projection stage, stage 0 writes `<hash>/Optimization.lean` and stage 1 writes
`<hash>/1_stubborn-por.lean` in the same content-addressed bundle directory. Verify
any generated certificate and its negative soundness mutations explicitly:

```sh
python3 proofs/check_generated.py --lean /path/to/lean --negative /printed/path/Optimization.lean
```

## Scope and Trusted Computing Base (TCB)

- **Proved by Lean (`StubbornPorCertificate.lean`):** discharges pairwise
  independence (`independent_diamond` via disjoint footprints, commutative
  `SetUnion`, and non-enabling mutually exclusive guards), NES soundness
  (`nes_sound`), symmetry orbit equivariance (`orbit_equivariant`), standalone
  multi-arrival BFS sleep-set reachability/deadlock preservation under
  per-state wakeup batch order `ord`
  (`sleep_sets_preserve_reachable_and_deadlock` and
  `constrained_sleep_sets_preserve_reachable_and_deadlock`), standalone
  stubborn-set + GSEA preservation (`stubborn_gsea_preserves_safety_and_deadlock`),
  and the unified
  combined stubborn-set + multi-arrival BFS sleep-set + delta-wakeup + GSEA
  cycle-proviso safety and deadlock preservation theorems
  (`combined_stubborn_sleep_gsea_preserves_safety_and_deadlock` and
  `constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock`) over
  both `System` and `ConstrainedSystem` and supported certified quotients.
- **Full pass contract:** see
  [docs/optimization.md](../../docs/optimization.md#guard-based-stubborn-sets-and-bfs-sleep-set-por)
  for the canonical list of supported guards/effects, precedence against
  `tau-confluence` and `sweep-line-progress`, whole-run refusals (including
  uncertified lossy `VIEW`s, temporal/liveness specs, `-tlc`, and `-noproject`),
  and trusted lowering/runtime layers.
