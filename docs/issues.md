# Open issues

This document tracks unresolved work. Fixed defects are removed; their changes and regression
coverage remain in Git history and the relevant design and testing documentation. Documented
TLC compatibility differences are tracked in
[compat.md](compat.md#3-documented-differences).
[bench/README.md](../bench/README.md#frozen-snapshot-provenance) preserves the initial snapshot's
provenance and historical failures. Fixes and later validation do not rewrite that frozen baseline.

## Full-model validation and performance follow-up

The following configurations in `bench/suite.json` remain open after `SA5.4XLARGE32` (16 vCPU,
32 GiB RAM, isolated cache, revisions `3e76703ee352`, `8319e5b91781`, and `87ba9e70`) verification. Timeouts and memory-limit exits
are recorded as diagnostic bounds, never as completed timings. The
[frozen observations](../bench/README.md#timeout-observations-at-the-freeze-point) retain the
original limits and TLC results.

| Configuration | Verified `SA5.4XLARGE32` observation (`3e76703ee352` / `8319e5b91781` / `87ba9e70`) | Primary bottleneck / remaining work |
|---|---|---|
| `KeyValueStore/MCKVSSafetyLarge` | Re-verified at `87ba9e70`: `default 16w` completes in `114.74 s` median (`49.7M` distinct states, certified `TxId × Key × Val` symmetry, `2.90 GiB` peak RSS; TLC timed out at `7,200 s` on `1w` and `16w`). `default 1w` completed a `1,129.07 s` warm-up (`49.7M` distinct states, `2.62 GiB` RSS), then its timed repeats were skipped by the single 60-minute spot lease. | Collect a full 3-sample `default 1w` record under a longer cloud lease (>70 min). |
| `NanoBlockchain/MCNanoLarge` | Re-verified at `87ba9e70`: `default 16w` completes in `19.15 s` median (`20,415,627` distinct states, down from `120,130,843` at `8319e5b91781`, `6.17 GiB` peak RSS) with certified `Aut(PrivateKey, PublicKey, Node; order 2) × Permutations(Hash)` symmetry; `default 1w` still times out at the `600 s` manifest limit (`5.14 GiB` RSS). | Single-worker execution exceeds the `600 s` manifest limit despite the state reduction; investigate single-worker compiled throughput or calibrate the manifest limit. |
| `ext/alpha-zk/MC_tlx_Zab_new_big` | Re-verified at `87ba9e70`: composed dead-field erasure and `.cfg` `SYMMETRY` reduced `default 16w` to `87,116,628` distinct states (`196,393,296` generated); the warm-up completed in `961.44 s` (`13,742 s` CPU, `16.0 GiB` RSS) and round 1 in `843.48 s` (`16.0 GiB` RSS), then further timed repeats were skipped by the 60-minute spot lease. `default 1w` was still running when the remaining lease cut it at `701.64 s` (manifest limit `1,800 s`). TLC timed out at `360 s` on `1w` and `16w`. | Collect a full 3-sample `default 16w` record under a longer cloud lease (~70 min) and reduce the per-pass cost below the 16-worker spot-lease budget; `1w` still requires single-worker throughput gains. |
| `ewd998/EWD998` | Re-verified at `87ba9e70`: `default 16w -maxmem 16G` completed both safety and liveness over all `248.0M` distinct states (`2.70B` generated, depth `104`) in a `1,464.88 s` warm-up (`6,138 s` CPU, `20.0 GiB` peak RSS); timed repeats were skipped by the 60-minute spot lease. `default 1w -maxmem 16G` was attempted at `87ba9e70` and its warm-up timed out at the remaining 60-minute lease cap (`2,635.94 s`, `2,555 s` CPU, `18.0 GiB` RSS; manifest limit `3,600 s`). TLC timed out at `7,200 s` on `1w` and `1,800 s` on `16w`. | Collect a full 3-sample `default 16w -maxmem 16G` record under a longer cloud lease (~120 min), and continue reducing liveness/search wall time. |
| `byzpaxos/BPConProof` | Re-verified at `3e76703ee352`: after `19541ae` (`Order` buffering skipped for certified equivariant reductions), `default 16w` no longer OOMs at `29.2 GiB`, but both `default 16w` (`21,261 s` CPU, `24.4 GiB` RSS) and `default 1w` (`1,809 s` CPU, `17.6 GiB` RSS) time out at the `1,800 s` manifest limit. TLC timed out at `3,600 s` (`1w`) and `7,200 s` (`16w`). | Equivariant reduction eliminated the `16w` OOM, but total unreduced/post-symmetry state-space work still exceeds `1,800 s` on `16w` and `1w`. |
| `ext/etcd-raft/Traceetcdraft` | Re-verified at `3e76703ee352`: both `default 1w` (`142.5 MiB` RSS) and `-tlc 1w` (`142.3 MiB` RSS) still time out at `300 s`. TLC timed out at `360 s` (1w) and fails `ASSUME TLCGet("config").worker = 1` on 16w. | Even after `77481b0` (read-only `NdJsonDeserialize`/`IOEnv` trace folding and path-memoized `CSVRecords`), trace validation of the full `example.ndjson` exceeds the `300 s` manifest limit; requires further trace-step evaluation speedup. |
| `ext/etcd-raft/MCetcdraft_3s_t2` | Re-verified at `3e76703ee352`: `default 1w` and `-tlc 1w` time out at `600 s` (`659.6 s` CPU, `17.2 GiB` RSS); `default 16w` and `-tlc 16w` reach `6.66M–6.77M` distinct states (`36.9M–37.9M` generated, depth 13) in `224–350 s` (`2,152–2,443 s` CPU) and are OOM-killed at `30.5 GiB` peak RSS on the 32 GiB host. TLC timed out at `360 s` (1w and 16w). | Even after `5256eba` (`SymView` → `orbit_fp` and word-level `Shape::Ref` comparison), `16w` exhausts host RAM at depth 13 and `1w` exceeds `600 s`; remaining bottlenecks are state memory footprint, host regions, and layout restarts. |
| `ext/etcd-raft/MCetcdraft_4s_t3_reconfig` | Re-verified at `3e76703ee352`: after `5256eba` (`SymView` → `orbit_fp` and word-level `Shape::Ref` comparison), both `default 16w` (`289–354 s` wall, `2,664–2,946 s` CPU) and `default 1w` (`1,241–1,356 s` wall, `1,494–1,603 s` CPU) are OOM-killed at `30.5 GiB` peak RSS on the 32 GiB host. TLC timed out at `360 s` (`1w` and `16w`). | Higher throughput after `5256eba` now reaches host RAM exhaustion before the `1,800 s` timeout; remaining bottlenecks are state memory footprint, host regions, and re-encoding. |
| `ext/elastic/consensus` | Re-verified at `3e76703ee352`: even after `e6011ff` (static union element seeds), both `default 16w` (`27,733 s` CPU, `16.4 GiB` RSS) and `default 1w` (`1,803 s` CPU, `15.6 GiB` RSS) time out at the `1,800 s` manifest limit. TLC timed out at `360 s` (`1w` and `16w`). | Remaining cost is symmetry fingerprinting, layout misses, host regions, and mixed/interpreted hot actions exceeding the `1,800 s` manifest limit. |
| `ext/zookeeper/FastLeaderElection_medium` | Re-verified at `3e76703ee352`: `default 1w` times out at `1,800 s` (`1,763.6 s` CPU, `17.2 GiB` RSS); `default 16w` times out at `1,800 s` (`9,664.2 s` CPU, `17.7 GiB` RSS). TLC timed out at `360 s` (1w and 16w). | Even after `e6011ff` (native `Seq` recursion and static union element seeds), both `1w` and `16w` exceed `1,800 s`; remaining bottlenecks are fingerprinting, encode/decode, and state-space throughput. |
| `c1cs/c1cs`, `dag-consensus/TLCSailfish2`, `detector_chan96/EnvironmentController`, `diskpaxos/MC_HDiskSynod` | Re-verified at `3e76703ee352`: all four `default 16w` runs time out at the `3,600 s` manifest limit (`c1cs`: `52,510 s` CPU / `17.6 GiB` RSS; `TLCSailfish2`: `12,936 s` CPU / `23.4 GiB` RSS; `EnvironmentController`: `45,230 s` CPU / `17.1 GiB` RSS; `MC_HDiskSynod`: `55,398 s` CPU / `18.8 GiB` RSS). At `87ba9e70`, `c1cs/c1cs` again did not complete within the remaining 60-minute spot lease: the `16w` warm-up was stopped at `2,569.05 s` (`20,154 s` CPU, `22.5 GiB` RSS) and the `1w` warm-up at `2,548.98 s` (`2,332 s` CPU, `18.6 GiB` RSS). TLC also timed out at `7,200 s` on both `1w` and `16w` for all four. | No automatic reduction applies (`Optimizations: none applicable`); raw state spaces exceed a 60-minute 16-worker budget (`c1cs` and `MC_HDiskSynod` also execute mixed host regions; `c1cs` and `EnvironmentController` retain liveness archives). Require either certified reductions or bounded representative configurations. |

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
