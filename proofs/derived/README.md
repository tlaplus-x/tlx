# Inductively derived state and sequential multi-projection composition

`DerivedStateCertificate.lean` (`TlxOptimization.DerivedStateRule`) proves exact
reachable-state bijection when one or more state coordinates (whole variables,
keyed maps `v[k] = g(C, k)`, or depth-1 fixed-schema record fields `r.f = f(C)`)
are inductively determined by retained core coordinates across every `Init` and
`Next` branch. In sequential composition, Stage 1 `DerivedState` stays at depth-1
fixed-schema record fields and hands its narrowed branches to Stage 2 `Erasure`,
which eliminates whole variables and nested fixed-schema record leaves via
`ErasureRule.RecordModel` (while flat downstream `PhaseField`/`EquivSym` bridges
decline partial record splits).

## Derived state + nested record-leaf erasure (`DerivedNestedErasure.tla`)

`DerivedNestedErasure.tla` proves `rec.nTimeout = 0` inductively in Stage 1
(`DerivedState`) and feeds the narrowed branches into Stage 2
(`ErasureRule.RecordModel`), erasing depth-2 `rec.cfg.trace` (including a
shadowed `@@` update) and depth-1 `rec.note` from the same record `rec` under
`GeneratedSequentialProjection` (5 generated / 4 distinct states under `-tlc`
reduced to 4 / 3).

```sh
target/release/tlx check proofs/derived/DerivedNestedErasure.tla -interp -optimize -noautosymmetry
```

## Standalone derived state (`CachedQuorum.tla`)

`CachedQuorum.tla` caches `cachedQuorum[n] = IsQuorum(votes[n], cfg[n])` and
holds an inductively constant map `cfg = [n \in Nodes |-> Nodes]`. Neither
equation is trusted from an invariant; both are checked inductively on every
`Init` and `Next` branch (`CastVote` and `Restart`, including total algebraic
simplification `IsQuorum({}, Nodes) = FALSE`), then eliminated from the state
fingerprint as a certified exact bijection (`GeneratedDerivedState`).

```sh
target/release/tlx check proofs/derived/CachedQuorum.tla -interp -optimize -noautosymmetry
```

## Sequential multi-stage composition (`ZabComposed.tla`)

`ZabComposed.tla` combines all four reduction stages in one composed pipeline:

1. `DerivedState` proves `recorder.nTimeout = 0` inductively and rewrites
   `recorder.nTimeout` in `Inv`.
2. `Erasure` eliminates the remaining unobserved record fields `recorder.pc`
   and `recorder.maxEpoch`, removing the entire `recorder` record from the
   projected `VIEW`.
3. `PhaseField` masks `learners[s]` to `{}` whenever `state[s] /= "LEADING"`.
4. `OrbitQuotient` composes declared `SYMMETRY Permutations(Server)` over the
   projected `VIEW` (`GeneratedSequentialSymmetry`, via `TlxOptimization.compose`
   without pairwise $N \times M$ certificate files).

```sh
target/release/tlx check proofs/derived/ZabComposed.tla -interp -optimize
target/release/tlx check proofs/derived/ZabComposed.tla -interp -optimize -noautosymmetry
```

Each command prints its generated `Optimization.lean` path. Verify any emitted
certificate and its negative mutation suite explicitly:

```sh
python3 proofs/check_generated.py --lean /path/to/lean --negative /printed/path/Optimization.lean
```

HIR lowering, totality/algebraic simplification checks, independent leaf
interpretation, and runtime `VIEW` / orbit execution remain trusted.
