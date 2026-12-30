# Konnov–Widder sender-anonymous message-counting projection

`MessageCountCertificate.lean` (`TlxOptimization.MessageCountRule`) and
`MessageCountSymCertificate.lean` (`TlxOptimization.MessageCountSymRule`) prove
exact reachable-state and `WF`/`SF`/LTL bisimulation when a subset buffer
variable `R` (`SUBSET Elem` or `[Idx -> SUBSET Elem]`) stays inductively
contained in a monotone global message pool `B`, receives messages without
filtering on unobserved sender/identity fields `U`, and is observed everywhere
exclusively through tag-only reads (cardinalities, emptiness tests, and
quantifiers inspecting only observed tag fields `T`).

The projected `VIEW` replaces `R` with its nested per-tag bucket-cardinality
map (`[i \in DOMAIN R |-> [t0 \in D0 |-> ... Cardinality({m \in R[i] : ...})]]`),
quotienting out sender identities while remaining equivariant under
`OrbitQuotient` and `TemporalSymCertificate` full-product symmetry.

## Safety and symmetry (`ConsensusSafety.tla`)

`ConsensusSafety.tla` models threshold-counting consensus over
`Proc = {p1, p2, p3}` and `Values = {v1, v2}` with global pool `sent` and
per-process receive buffers `rcvd[p] \subseteq sent`. `IndStrengthens` is
discharged inductively, `rcvd` is projected to per-value bucket counts
(`GeneratedMessageCount`), and `Permutations(Proc) x Permutations(Values)`
composes directly over the projected count map (`GeneratedMessageCountSymmetry`).

```sh
target/release/tlx check proofs/msg_count/ConsensusSafety.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/msg_count/ConsensusSafety.tla -interp -optimize
```

## Temporal liveness with `WF_vars` and symmetry (`ConsensusLiveness.tla`)

`ConsensusLiveness.tla` adds `SPECIFICATION Spec` (`WF_vars(Next)`) and
`PROPERTY EventuallyAllDecided`. Standalone temporal projection emits
`GeneratedMessageCount` with 2-round concrete periodic lasso lifting
(`reduced_lasso_lifts`), and symmetry composition emits
`GeneratedMessageCountTemporalSymmetry` with two-stage constructive concrete
periodic lasso lifting (`quotient_lasso_lifts`).

```sh
target/release/tlx check proofs/msg_count/ConsensusLiveness.tla -interp -optimize -noautosymmetry
target/release/tlx check proofs/msg_count/ConsensusLiveness.tla -interp -optimize
```

## Multi-tag tuple messages and `Int` scalarset (`TupleTwoTags.tla`)

`TupleTwoTags.tla` uses 3-tuple messages `<<kind, val, sndr>>` with two
observed tag fields, `0..2` integer process indices (`Int` scalarset), and
explicit `msg \in sent /\ ~(msg \in rcvd[p])` receive syntax, certifying
`sorts_valid` alongside `GeneratedMessageCountSymmetry`.

```sh
target/release/tlx check proofs/msg_count/TupleTwoTags.tla -interp -optimize
```

Each command prints its generated `Optimization.lean` path. Verify any emitted
certificate and its negative mutation suite explicitly:

```sh
python3 proofs/check_generated.py --lean /path/to/lean --negative /printed/path/Optimization.lean
```

HIR lowering, totality checks, and runtime `VIEW` / orbit execution remain trusted.
