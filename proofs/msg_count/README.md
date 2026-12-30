# Message-count projection (`MessageCountCertificate.lean`)

`MessageCountCertificate.lean` (`TlxOptimization.MessageCountRule`, over
`FiniteBagPrelude.lean`, `PipelineCertificate.lean`, `TemporalLogic.lean`, and
`TemporalProjection.lean`) proves an exact non-stuttering strong bisimulation
when a subset-monotone message buffer `R` (`SUBSET Elem` or `[Idx -> SUBSET Elem]`)
is bounded inductively by a monotone pool `B` (`R ⊆ B`), elements `Elem` are flat
records or direct-arity flat tuples partitioned into observed tag fields `T` and
unobserved identity fields `U` (`|D_U| >= 2`), and every remaining observation of
`R` depends solely on per-tag bucket cardinalities.

These standalone fixtures exercise `GeneratedMessageCount` without symmetry
composition (symmetry composition is deferred to a separate stage):

- `BroadcastSafety.tla`: indexed record buffer `[Proc -> SUBSET Msg]` with
  monotone dynamic pool `bcast`, `TypeOK` / `rcvd[p] \subseteq bcast` discharge,
  and nested `UNCHANGED <<<<bcast, rcvd>>, pc>>`.
- `BroadcastConstrained.tla`: constrained safety with `CONSTRAINT`,
  `ACTION_CONSTRAINT`, and `[][A]_vars` action `PROPERTY`.
- `BroadcastLiveness.tla`: fair temporal liveness with both `WF_vars(Next)` and
  computed fairness subscript `WF_<<Cardinality(rcvd[1])>>(Next)` verified via
  `trace_projects`, `reduced_trace_lifts`, `temporal_optimization_correct`, and
  2-round `reduced_lasso_lifts`.
- `FlatTupleBuffer.tla`: scalar flat ternary tuple buffer `{1, 2} \X {1, 2} \X {0}`
  using `m \in pool /\ m \notin rcvd` and direct-arity tuple `TypeOK` discharge.

```sh
target/release/tlx check proofs/msg_count/BroadcastSafety.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/msg_count/BroadcastConstrained.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/msg_count/BroadcastLiveness.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/msg_count/FlatTupleBuffer.tla -interp -optimize -noautosymmetry
```

Each command prints its generated `Optimization.lean` path. Verify any emitted
certificate and its negative mutation suite explicitly:

```sh
python3 proofs/check_generated.py --lean /path/to/lean --negative /printed/path/Optimization.lean
```

HIR lowering, totality checks, and runtime `VIEW` execution remain trusted.
