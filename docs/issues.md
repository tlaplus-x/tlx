# Open issues

This document tracks unresolved work. Fixed defects are removed; their changes and regression
coverage remain in Git history and the relevant design and testing documentation. Documented
TLC compatibility differences are tracked in
[compat.md](compat.md#3-documented-differences).
[bench/README.md](../bench/README.md#frozen-snapshot-provenance) preserves the initial snapshot's
provenance and historical failures. Fixes and later validation do not rewrite that frozen baseline.

## Full-model validation and performance follow-up

The observations below come from `SA5.4XLARGE32` (16 vCPU, 32 GiB RAM, isolated cache) at revision
`43db1060d0b4`. Timeouts and memory-limit exits are recorded as diagnostic bounds, never as completed
timings; the [frozen observations](../bench/README.md) retain the original limits and TLC results.

### Calibrated multi-worker entries

These entries replace single-worker runs that needed more serial CPU time than the manifest limit.
The 16-worker runs are in `bench/suite.json`; their Wave 2 measurement on `SA5.4XLARGE32` is still
pending, so they stay `unpinned`.

| Configuration | Verified `SA5.4XLARGE32` observation (`43db1060d0b4`) | Remaining work |
|---|---|---|
| `KeyValueStore/MCKVSSafetyLarge` | `compile 16w` completes in 364.3 s median (49.7M distinct states, certified `TxId × Key × Val` symmetry, 3.44 GiB peak RSS, 5,805 s CPU; TLC timed out at 7,200 s on 1w and 16w). `default 1w` timed out against the 1,800 s manifest limit. | Measure the calibrated `compile 16w` + `default 16w` runs in Wave 2. |
| `ext/alpha-zk/MC_tlx_Zab_new_big` | `compile 16w -tlc` completes in 589.8–672.0 s across timed runs (167.9M distinct states, 7.61 GiB peak RSS, 9,352 s CPU; TLC timed out at 360 s on 1w and 16w). `default 1w` timed out against the 1,800 s limit. | Measure the calibrated `compile 16w -tlc` + `default 16w` runs in Wave 2. |

### Retired upstream configurations

The configurations below cannot complete within `SA5.4XLARGE32` capacity: their raw state spaces
exceed a 50-minute 16-worker budget, and TLC also timed out in the frozen baseline (`3,600 s` for
`BPConProof` on one worker, `7,200 s` otherwise). They are no longer suite entries; each specification is measured as the bounded
representative configuration listed beside it instead (`bench/Repr*`, documented in
[bench/README.md](../bench/README.md)), so tlx and TLC check the same TLA+ module and properties
with a finite configuration. Full-size checking remains open engine work: it needs certified
reductions, not a manifest change.

| Configuration | Verified `SA5.4XLARGE32` observation (`43db1060d0b4`) | Bounded replacement | Remaining work |
|---|---|---|---|
| `byzpaxos/BPConProof` | Even with certified `Permutations(Value) × Permutations(Acceptor)` symmetry, `compile 16w` reaches 471.3M distinct states at depth 3 (969k queued) and stops out of memory at 29.2 GiB RSS past its 15.6 GiB budget; `default 1w` timed out at 1,425 s. TLC timed out at 3,600 s (1w) and 7,200 s (16w). | `bench/ReprBPConProof` (one value, one good acceptor plus the fake acceptor, one ballot) | Certify a reduction for the unbounded message sets that `facceptor` injects into `bmsgs`. |
| `dag-consensus/TLCSailfish2` | `compile 16w` timed out at ~3,000 s (15,303 s CPU, 24.8 GiB RSS); TLC timed out at 7,200 s on 1w and 16w. | `bench/ReprTLCSailfish2` (four rounds, DAG capped at 13 vertices) | Certify a reduction for the five-round DAG search; the bounded configuration keeps the upstream invariant and property set. |
| `c1cs/c1cs` | `compile 16w` timed out at ~2,940 s; no automatic reduction applies and the specification also carries the `Termination` liveness property. TLC timed out at 7,200 s on 1w and 16w. | `bench/ReprC1CS` (one proposed value, received set capped at `N - T` PROPOSED messages per process) | Certify a reduction for the unbounded received-message sets. |
| `detector_chan96/EnvironmentController` | `compile 16w` timed out at ~3,100 s; symmetry is unsound for its liveness properties. TLC spends more than two hours on the upstream configuration. | `bench/ReprEnvironmentController` (`d0 = 1` and clock-like components capped at 2, including the message age the upstream configuration leaves unconstrained) | Certify a reduction for the partial-synchrony clock and message state space. |
| `diskpaxos/MC_HDiskSynod` | `compile 16w` timed out at ~2,940 s and executes mixed host regions; TLC timed out at 7,200 s on 1w and 16w. | `bench/ReprMC_HDiskSynod` (one input and one ballot per process) | Certify a reduction for the disk-block and ballot maps. |

### Other open configurations

| Configuration | Verified `SA5.4XLARGE32` observation (`43db1060d0b4`) | Primary bottleneck / remaining work |
|---|---|---|
| `ewd998/EWD998` | `compile 16w -maxmem 16G` finished exploring all 248.0M distinct states (2.70B generated, depth 104) in 313.9 s, then exited at liveness checking needing ~23,296 MiB for its behavior graph (2.41B edges). On the current engine, both the `default 16w -maxmem 24G` and the `compile 16w -maxmem 24G` `SA5.4XLARGE32` probes stop out of memory after 244.3M distinct states (depth 72, 29,164 MiB held past the 24,576 MiB budget) while buffering the representatives of a wide level — the candidate buffer is not spillable, so no `-maxmem` budget up to the host's ~30 GiB cap completes it. TLC timed out at 7,200 s (1w) and 1,800 s (16w). | Re-enable representative-candidate elision (or spill) for this model's symmetry before registering a 16-worker entry; the configuration is retired from `bench/suite.json` until then. |
| `TLC/TestMCReachability` | `compile 16w` explores 637M–776M distinct states (1.10B–1.34B generated, depth 52) and is OOM-killed at ~30.2 GiB RSS before finding the liveness counterexample (TLC finds it in 462.3 s / 16w at 26.2M states and 1,492.2 s / 1w at 17.7M states). | Periodic closed-subgraph liveness checking does not run after compiled pre-run resume while `live_pre` remains non-empty; enable periodic checks on resumed runs so early liveness violations stop before BFS exhausts memory. |
| `ext/etcd-raft/Traceetcdraft` | Both `default 1w` and `compile 1w -tlc` timed out at 300 s (147 MiB RSS). TLC timed out at 360 s (1w) and fails `ASSUME TLCGet("config").worker = 1` on 16w. | Bounded 15 s `-stats` shows `units=0` with 640 host regions and 3.99 s spent on 1 pre-run state; pure-reader `NdJsonDeserialize`/`IOEnv` trace inputs are re-evaluated instead of folded/memoized once. |
| `ext/etcd-raft/MCetcdraft_3s_t2` | `compile 1w/16w -tlc` and `default 1w/16w` all timed out at 600 s (16w: ~9,000 s CPU, 4.22 GiB RSS). TLC timed out at 360 s (1w and 16w). | Bounded 15 s `-stats` shows `fingerprint` taking ~80% of search time (7.70 s) due to `SymView` decoding `Ref` slots under non-equivariant `SYMMETRY`, plus 218 host regions and layout restarts. |
| `ext/etcd-raft/MCetcdraft_4s_t3_reconfig` | `compile 1w -tlc` timed out at 1,800 s; `compile 16w -tlc` timed out at 1,105 s remaining lease (14,320 s CPU, 4.89 GiB RSS). TLC timed out at 360 s (1w and 16w). | Same `SymView` / non-equivariant `SYMMETRY` fingerprinting bottleneck (`fingerprint` 6.96 s in 15 s `-stats`, 253 host regions, 1.83 s re-encoding). |
| `ext/elastic/consensus` | `compile 1w -tlc` timed out at 1,800 s (5.60 GiB RSS); `compile 16w -tlc` timed out at 1,202 s remaining lease (18,697 s CPU, 15.7 GiB RSS). TLC timed out at 360 s (1w and 16w). | Bounded 15 s `-stats` shows symmetry encoding-permutation fingerprinting (3.77 s), 7 layout misses (8 model builds), 105 host regions, and mixed/interpreted hot actions. |
| `ext/zookeeper/FastLeaderElection_medium` | `compile 1w -tlc` timed out at 1,800 s (9.55 GiB RSS); `compile 16w -tlc` did not complete within the remaining lease. TLC timed out at 360 s (1w and 16w). | Bounded 15 s `-stats` shows 427 state words, ~28k fallback calls per `ReceiveNotmsg` action from recursive sequence filtering, and 5.0 s combined in fingerprinting and encode/decode. |

## Measurement quality and high-speedup validation

Four frozen default-mode configurations have a sample range divided by the median above 25%:
`MultiCarElevator/ElevatorSafetyLarge`, `Prisoners_Single_Switch/PrisonerSolo`,
`SpecifyingSystems/AsynchronousInterface/AsynchInterface` and `barriers/Barrier`.
Keep their samples visible and repeat measurements before using them to establish small changes.

The [audit of ratios above 100x](research/speedup-audit.md) identifies further validation work:
repeated TLC measurements on the same instance, explicit cache conditions, comparable runs with
and without automatic reduction, and per-property correctness checks. The per-property check is now
automated: reduced probes in `tests/specs/` (`TP1`-`TP7`) make each temporal and refinement property
shape of the >100x cohort false one property at a time, and `cargo test` plus `scripts/spectest.py`
require `tlx` to report the named violation with a counterexample in default and `-tlc` modes, with
TLC confirming the property and validating the lasso. Matching counts and a log line announcing
liveness checking alone still do not prove that every configured property is correct; the probes
cover the cohort's shapes, not every configuration.
