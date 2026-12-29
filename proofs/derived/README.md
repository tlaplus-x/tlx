# Inductively derived state and sequential multi-projection composition

`DerivedStateCertificate.lean` (`TlxOptimization.DerivedStateRule`) proves exact
reachable-state bijection when one or more state coordinates (whole variables,
keyed maps `v[k] = g(C, k)`, or fixed-schema record fields `r.f = f(C)`) are
inductively determined by retained core coordinates across every `Init` and
`Next` branch.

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
