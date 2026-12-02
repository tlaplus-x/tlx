# Open issues

This document tracks unresolved work. Fixed defects are removed; their changes and regression
coverage remain in Git history and the relevant design and testing documentation. Documented
TLC compatibility differences are tracked in
[compat.md](compat.md#3-documented-differences).
[bench/README.md](../bench/README.md#frozen-snapshot-provenance) preserves the initial snapshot's
provenance and historical failures. Fixes and later validation do not rewrite that frozen baseline.

## Full-model validation and performance follow-up

The following configurations in `bench/suite.json` remain open after `SA5.4XLARGE32` (16 vCPU,
32 GiB RAM, isolated cache, revision `43db1060d0b4` and `3e76703ee352` for re-verified `medium`
configurations) verification. Timeouts and memory-limit exits
are recorded as diagnostic bounds, never as completed timings. The
[frozen observations](../bench/README.md#timeout-observations-at-the-freeze-point) retain the
original limits and TLC results.

| Configuration | Verified `SA5.4XLARGE32` observation (`43db1060d0b4` / `3e76703ee352`) | Primary bottleneck / remaining work |
|---|---|---|
| `KeyValueStore/MCKVSSafetyLarge` | `compile 16w` completes in 364.3 s median (49.7M distinct states, certified `TxId × Key × Val` symmetry, 3.44 GiB peak RSS, 5,805 s CPU; TLC timed out at 7,200 s on 1w and 16w). `default 1w` timed out against the 1,800 s manifest limit. | Single-worker execution exceeds the 1,800 s limit due to ~5,800 s of serial CPU work; requires manifest calibration or further single-worker throughput gains. |
| `ext/alpha-zk/MC_tlx_Zab_new_big` | `compile 16w -tlc` completes in 589.8–672.0 s across timed runs (167.9M distinct states, 7.61 GiB peak RSS, 9,352 s CPU; TLC timed out at 360 s on 1w and 16w). `default 1w` timed out against the 1,800 s limit. | Single-worker execution requires ~9,350 s of serial CPU work, exceeding the 1,800 s manifest limit. |
| `ewd998/EWD998` | `compile 16w -maxmem 16G` finishes exploring all 248.0M distinct states (2.70B generated, depth 104) in 313.9 s min, then exits at liveness checking needing ~23,296 MiB for its behavior graph (2.41B edges) over `-maxmem 16G`. `default 1w -maxmem 16G` timed out; TLC timed out at 7,200 s (1w) and 1,800 s (16w). | Compact or spill liveness behavior-graph CSR storage to fit `-maxmem 16G`, or raise the configured memory budget on 32 GiB hosts. |
| `TLC/TestMCReachability` | `compile 16w` explores 637M–776M distinct states (1.10B–1.34B generated, depth 52) and is OOM-killed at ~30.2 GiB RSS before finding the liveness counterexample (TLC finds it in 462.3 s / 16w at 26.2M states and 1,492.2 s / 1w at 17.7M states). | Engine fix landed on `main` (`7721996`): periodic closed-subgraph liveness checks now run after a compiled pre-run resume (`live_pre` is reconstructed while it remains non-empty), so an early liveness violation stops before BFS exhausts memory. Pending cloud suite re-verification. |
| `byzpaxos/BPConProof` | Even with certified `Permutations(Value) × Permutations(Acceptor)` symmetry, `compile 16w` reaches 471.3M distinct states at depth 3 (969k queued) and stops out of memory at 29.2 GiB RSS past its 15.6 GiB budget; `default 1w` timed out at 1,425 s. TLC timed out at 3,600 s (1w) and 7,200 s (16w). | Engine fix landed on `main` (`19541ae`): multi-worker level-candidate buffering (`Order`) is skipped for certified equivariant reductions, so wide levels no longer retain representatives in memory. Pending cloud suite re-verification. |
| `ext/etcd-raft/Traceetcdraft` | Re-verified at `3e76703ee352`: both `default 1w` (`142.5 MiB` RSS) and `-tlc 1w` (`142.3 MiB` RSS) still time out at `300 s`. TLC timed out at `360 s` (1w) and fails `ASSUME TLCGet("config").worker = 1` on 16w. | Even after `77481b0` (read-only `NdJsonDeserialize`/`IOEnv` trace folding and path-memoized `CSVRecords`), trace validation of the full `example.ndjson` exceeds the `300 s` manifest limit; requires further trace-step evaluation speedup. |
| `ext/etcd-raft/MCetcdraft_3s_t2` | Re-verified at `3e76703ee352`: `default 1w` and `-tlc 1w` time out at `600 s` (`659.6 s` CPU, `17.2 GiB` RSS); `default 16w` and `-tlc 16w` reach `6.66M–6.77M` distinct states (`36.9M–37.9M` generated, depth 13) in `224–350 s` (`2,152–2,443 s` CPU) and are OOM-killed at `30.5 GiB` peak RSS on the 32 GiB host. TLC timed out at `360 s` (1w and 16w). | Even after `5256eba` (`SymView` → `orbit_fp` and word-level `Shape::Ref` comparison), `16w` exhausts host RAM at depth 13 and `1w` exceeds `600 s`; remaining bottlenecks are state memory footprint, host regions, and layout restarts. |
| `ext/etcd-raft/MCetcdraft_4s_t3_reconfig` | `compile 1w -tlc` timed out at 1,800 s; `compile 16w -tlc` timed out at 1,105 s remaining lease (14,320 s CPU, 4.89 GiB RSS). TLC timed out at 360 s (1w and 16w). | Engine fix landed on `main` (`5256eba`): the same bijective tuple `SymView` → `orbit_fp` and `Shape::Ref` word-level comparison path; remaining cost is host regions and re-encoding. Pending cloud suite re-verification. |
| `ext/elastic/consensus` | `compile 1w -tlc` timed out at 1,800 s (5.60 GiB RSS); `compile 16w -tlc` timed out at 1,202 s remaining lease (18,697 s CPU, 15.7 GiB RSS). TLC timed out at 360 s (1w and 16w). | Engine fixes landed on `main` (`e6011ff`): static union element seeds remove the recursive sequence-shape inference from this model's hot actions (and native `Seq` recursion, below for `FastLeaderElection_medium`). The frozen 15 s `-stats` profile (symmetry encoding-permutation fingerprinting 3.77 s, 7 layout misses / 8 model builds, 105 host regions, mixed/interpreted hot actions) predates the fix and cannot establish the post-fix result. Pending cloud suite re-verification. |
| `ext/zookeeper/FastLeaderElection_medium` | Re-verified at `3e76703ee352`: `default 1w` times out at `1,800 s` (`1,763.6 s` CPU, `17.2 GiB` RSS); `default 16w` times out at `1,800 s` (`9,664.2 s` CPU, `17.7 GiB` RSS). TLC timed out at `360 s` (1w and 16w). | Even after `e6011ff` (native `Seq` recursion and static union element seeds), both `1w` and `16w` exceed `1,800 s`; remaining bottlenecks are fingerprinting, encode/decode, and state-space throughput. |
| `c1cs/c1cs`, `dag-consensus/TLCSailfish2`, `detector_chan96/EnvironmentController`, `diskpaxos/MC_HDiskSynod` | All four timed out on `compile 16w` at ~2,938–3,113 s (e.g., `TLCSailfish2` reached 15,303 s CPU and 24.8 GiB RSS). TLC also timed out at 7,200 s on both 1w and 16w for all four. | No automatic reduction applies (`Optimizations: none applicable`); raw state spaces exceed a 50-minute 16-worker budget (`c1cs` and `MC_HDiskSynod` also execute mixed host regions; `c1cs` and `EnvironmentController` retain liveness archives). Require either certified reductions or bounded representative configurations. |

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
