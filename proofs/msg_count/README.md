# Message-count projection (`MessageCountCertificate.lean`, `MessageCountSymCertificate.lean`)

`MessageCountCertificate.lean` (`TlxOptimization.MessageCountRule`, over
`FiniteBagPrelude.lean`, `PipelineCertificate.lean`, `TemporalLogic.lean`, and
`TemporalProjection.lean`) proves an exact non-stuttering strong bisimulation
when a subset-monotone message buffer `R` (`SUBSET Elem` or `[Idx -> SUBSET Elem]`)
is bounded inductively by a monotone pool `B` (`R ⊆ B`), elements `Elem` are flat
records or direct-arity flat tuples partitioned into observed tag fields `T` and
unobserved identity fields `U` (`|D_U| >= 2`), and every remaining observation of
`R` depends solely on per-tag bucket cardinalities.

`MessageCountSymCertificate.lean` (`TlxOptimization.MessageCountSymRule`, over
`EquivSymCertificate.lean`, `OrbitQuotient.lean`, `TemporalSymCertificate.lean`,
and `TemporalSymBridge.lean`) composes `MessageCountRule` with equivariant
full-product symmetry (over `Model`, opaque `Str`, and sort-separated `Int`
scalarset groups, including declared `.cfg` `SYMMETRY`) into one connected
`GeneratedMessageCountSymmetry` (safety and constrained safety, with `sorts_valid`
when `Int` scalarsets are active) or `GeneratedMessageCountTemporalSymmetry`
(Emerson–Sistla `WF`/`SF` fair temporal liveness with constructive two-stage
`quotient_lasso_lifts`) certificate over a single concrete source model.

These fixtures exercise standalone `GeneratedMessageCount`, composed
`GeneratedMessageCountSymmetry`, and composed
`GeneratedMessageCountTemporalSymmetry`:

- `BroadcastSafety.tla`: indexed record buffer `[Proc -> SUBSET Msg]` (`Proc = {1, 2}`
  `Int` scalarset) with monotone dynamic pool `bcast`, `TypeOK` / `rcvd[p] \subseteq bcast`
  discharge, and nested `UNCHANGED <<<<bcast, rcvd>>, pc>>` (`GeneratedMessageCount`
  with `-noautosymmetry`; `GeneratedMessageCountSymmetry` with `sorts_valid` under
  automatic symmetry).
- `BroadcastConstrained.tla`: constrained safety with `CONSTRAINT`,
  `ACTION_CONSTRAINT`, and `[][A]_vars` action `PROPERTY` (`GeneratedMessageCount`
  standalone; `GeneratedMessageCountSymmetry` with `msg_count_constrained_certificate`,
  `symmetry_constrained_certificate`, and `sorts_valid` under automatic symmetry).
- `BroadcastLiveness.tla`: standalone fair temporal liveness with both `WF_vars(Next)`
  and computed fairness subscript `WF_<<Cardinality(rcvd[1])>>(Next)` verified via
  `trace_projects`, `reduced_trace_lifts`, `temporal_optimization_correct`, and
  2-round `reduced_lasso_lifts`.
- `FlatTupleBuffer.tla`: scalar flat ternary tuple buffer `{1, 2} \X {1, 2} \X {0}`
  using `m \in pool /\ m \notin rcvd` and direct-arity tuple `TypeOK` discharge.
- `TupleTwoTags.tla`: indexed flat 3-tuple buffer `{"echo", "ready"} \X Proc \X Proc`
  (`Proc == 1..N` `Int` scalarset) with 2 observed tag fields (one `Plain` string,
  one `IntKey` tag) and 1 unobserved `IntKey` sender (`GeneratedMessageCountSymmetry`
  with `sorts_valid` and `ScalarsetLayout`-guided `VIEW` canonicalization).
- `ConsensusLiveness.tla`: fair temporal liveness (`WF_vars(Next)`) with declared
  `.cfg` `SYMMETRY` (`Permutations(Proc) \cup Permutations(Values)`) emitting
  `GeneratedMessageCountTemporalSymmetry` (`trace_projects`, `quotient_trace_lifts`,
  `temporal_optimization_correct`, `orbit_finite`, and `quotient_lasso_lifts`).

```sh
target/release/tlx check proofs/msg_count/BroadcastSafety.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/msg_count/BroadcastConstrained.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/msg_count/BroadcastLiveness.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/msg_count/FlatTupleBuffer.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/msg_count/BroadcastSafety.tla -interp -optimize
target/release/tlx check proofs/msg_count/BroadcastConstrained.tla -interp -optimize
target/release/tlx check proofs/msg_count/TupleTwoTags.tla -interp -optimize
target/release/tlx check proofs/msg_count/ConsensusLiveness.tla -interp -optimize
```

Each command prints its generated `Optimization.lean` path. Verify any emitted
certificate and its negative mutation suite explicitly:

```sh
python3 proofs/check_generated.py --lean /path/to/lean --negative /printed/path/Optimization.lean
```

HIR lowering, totality checks, group closure, and runtime `VIEW` / orbit execution
remain trusted.
