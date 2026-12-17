# Open issues

This document tracks unresolved work. Fixed defects are removed; their changes and regression
coverage remain in Git history and the relevant design and testing documentation. Documented
TLC compatibility differences are tracked in
[compat.md](compat.md#3-documented-differences).
[bench/README.md](../bench/README.md#frozen-snapshot-provenance) preserves the initial snapshot's
provenance and historical failures. Fixes and later validation do not rewrite that frozen baseline.

## Full-model validation and performance follow-up

The following configurations in `bench/suite.json` remain open after `SA5.4XLARGE32` (16 vCPU,
32 GiB RAM, isolated cache, revisions `3e76703ee352`, `764e56ca8afd`, and `8319e5b91781`) verification. Timeouts and memory-limit exits
are recorded as diagnostic bounds, never as completed timings. The
[frozen observations](../bench/README.md#timeout-observations-at-the-freeze-point) retain the
original limits and TLC results.

| Configuration | Verified `SA5.4XLARGE32` observation (`3e76703ee352` / `764e56ca8afd` / `8319e5b91781`) | Primary bottleneck / remaining work |
|---|---|---|
| `KeyValueStore/MCKVSSafetyLarge` | Re-verified at `8319e5b91781`: `default 16w` completes in `109.81 s` median (`49.7M` distinct states, certified `TxId × Key × Val` symmetry, `2.89 GiB` peak RSS; TLC timed out at `7,200 s` on `1w` and `16w`). `default 1w` now completes within the `1,800 s` manifest limit (`1,039.81 s` wall, `1,041.27 s` CPU, `2.63 GiB` peak RSS on round 1 after a `1,119.66 s` warm-up), though collecting all 3 timed repeats exceeds a single 60-minute spot lease. | Collect a full 3-sample `default 1w` record under a longer cloud lease (>70 min). |
| `ext/alpha-zk/MC_tlx_Zab_new_big` | Re-verified at `3e76703ee352`: `default 16w` completes in `667.89 s` median (`167.9M` distinct states, `16.3 GiB` peak RSS, `9,829 s` CPU; TLC timed out at `360 s` on `1w` and `16w`). `default 1w` still times out against the `1,800 s` manifest limit (`1,819.0 s` CPU, `15.7 GiB` RSS). | Single-worker execution requires ~9,800 s of serial CPU work, exceeding the `1,800 s` manifest limit. |
| `MultiPaxos-SMR/MultiPaxos_MC` | Re-verified at `8319e5b91781`: `default 16w` completes in `93.31 s` median (`37.1M` distinct states, `7.85 GiB` peak RSS — down from `15.27 GiB` at `3e76703ee352`; TLC takes `488.26 s` at `16w` and timed out at `3,600 s` at `1w`), while `default 1w` still times out at the `900 s` manifest limit (`908.6 s` CPU, `7.68 GiB` peak RSS; no longer spilling). | Peak RSS no longer hits the `15.27 GiB` spill threshold, but single-worker serial CPU work (`~1,411 s` total CPU at `16w`) still exceeds the `900 s` manifest limit. |
| `ewd998/EWD998` | Verified at `764e56ca8afd`: after `2988424e` (direct 1-state tableau search on the mmap-backed CSR), `default 16w -maxmem 16G` completes all `3/3` timed repeats in `1,656.04 s` median (`248.0M` distinct states, `2.70B` generated, depth `104`, `5,546.48 s` median aggregate CPU across 16 workers, `22.8 GiB` median peak RSS including mmap page cache; also confirmed passing on a single warm-up pass at `8319e5b91781` in `1,767.23 s` wall / `5,892.24 s` CPU / `23.1 GiB` peak RSS; TLC timed out at `1,800 s` on `16w` and `7,200 s` on `1w`). `default 1w -maxmem 16G` still times out at the `3,600 s` manifest limit (`3,439 s` CPU, `20.1 GiB` peak RSS at `764e56ca8afd`). | Single-worker execution hits the `3,600 s` manifest wall-time limit (`3,439 s` CPU consumed before termination; `16w` uses `5,546.48 s` median aggregate CPU); requires further single-worker BFS/liveness throughput gains. |
| `byzpaxos/BPConProof` | Re-verified at `3e76703ee352`: after `19541ae` (`Order` buffering skipped for certified equivariant reductions), `default 16w` no longer OOMs at `29.2 GiB`, but both `default 16w` (`21,261 s` CPU, `24.4 GiB` RSS) and `default 1w` (`1,809 s` CPU, `17.6 GiB` RSS) time out at the `1,800 s` manifest limit. TLC timed out at `3,600 s` (`1w`) and `7,200 s` (`16w`). | Equivariant reduction eliminated the `16w` OOM, but total unreduced/post-symmetry state-space work still exceeds `1,800 s` on `16w` and `1w`. |
| `ext/etcd-raft/Traceetcdraft` | Re-verified at `3e76703ee352`: both `default 1w` (`142.5 MiB` RSS) and `-tlc 1w` (`142.3 MiB` RSS) still time out at `300 s`. TLC timed out at `360 s` (1w) and fails `ASSUME TLCGet("config").worker = 1` on 16w. | Even after `77481b0` (read-only `NdJsonDeserialize`/`IOEnv` trace folding and path-memoized `CSVRecords`), trace validation of the full `example.ndjson` exceeds the `300 s` manifest limit; requires further trace-step evaluation speedup. |
| `ext/etcd-raft/MCetcdraft_3s_t2` | Re-verified at `3e76703ee352`: `default 1w` and `-tlc 1w` time out at `600 s` (`659.6 s` CPU, `17.2 GiB` RSS); `default 16w` and `-tlc 16w` reach `6.66M–6.77M` distinct states (`36.9M–37.9M` generated, depth 13) in `224–350 s` (`2,152–2,443 s` CPU) and are OOM-killed at `30.5 GiB` peak RSS on the 32 GiB host. TLC timed out at `360 s` (1w and 16w). | Even after `5256eba` (`SymView` → `orbit_fp` and word-level `Shape::Ref` comparison), `16w` exhausts host RAM at depth 13 and `1w` exceeds `600 s`; remaining bottlenecks are state memory footprint, host regions, and layout restarts. |
| `ext/etcd-raft/MCetcdraft_4s_t3_reconfig` | Re-verified at `3e76703ee352`: after `5256eba` (`SymView` → `orbit_fp` and word-level `Shape::Ref` comparison), both `default 16w` (`289–354 s` wall, `2,664–2,946 s` CPU) and `default 1w` (`1,241–1,356 s` wall, `1,494–1,603 s` CPU) are OOM-killed at `30.5 GiB` peak RSS on the 32 GiB host. TLC timed out at `360 s` (`1w` and `16w`). | Higher throughput after `5256eba` now reaches host RAM exhaustion before the `1,800 s` timeout; remaining bottlenecks are state memory footprint, host regions, and re-encoding. |
| `ext/elastic/consensus` | Re-verified at `3e76703ee352`: even after `e6011ff` (static union element seeds), both `default 16w` (`27,733 s` CPU, `16.4 GiB` RSS) and `default 1w` (`1,803 s` CPU, `15.6 GiB` RSS) time out at the `1,800 s` manifest limit. TLC timed out at `360 s` (`1w` and `16w`). | Remaining cost is symmetry fingerprinting, layout misses, host regions, and mixed/interpreted hot actions exceeding the `1,800 s` manifest limit. |
| `ext/zookeeper/FastLeaderElection_medium` | Re-verified at `3e76703ee352`: `default 1w` times out at `1,800 s` (`1,763.6 s` CPU, `17.2 GiB` RSS); `default 16w` times out at `1,800 s` (`9,664.2 s` CPU, `17.7 GiB` RSS). TLC timed out at `360 s` (1w and 16w). | Even after `e6011ff` (native `Seq` recursion and static union element seeds), both `1w` and `16w` exceed `1,800 s`; remaining bottlenecks are fingerprinting, encode/decode, and state-space throughput. |
| `c1cs/c1cs`, `detector_chan96/EnvironmentController` | Re-verified at `764e56ca8afd`: both `default 16w` runs still time out at the `3,600 s` manifest limit (`c1cs`: `52,170 s` CPU / `15.6 GiB` RSS; `EnvironmentController`: `46,158 s` CPU / `14.3 GiB` RSS). TLC also timed out at `7,200 s` on both `1w` and `16w` for both models. | Automatic temporal symmetry still reports `Optimizations: none applicable.` on both specs: `Proc = 1..N` temporal quantifiers (`Termination`, `StrongCompleteness`, `EventuallyStrongAccuracy`) expand to per-process pinned integer-literal temporal atoms, and `c1cs` additionally uses `CHOOSE` over `Values`; raw state spaces exceed a 60-minute 16-worker budget (`c1cs` also executes mixed host regions and both retain liveness archives). Requires certified orbit-indexed temporal quantifier symmetry (and `CHOOSE` symmetry for `c1cs`) to apply quotient liveness reduction. |
| `dag-consensus/TLCSailfish2`, `diskpaxos/MC_HDiskSynod` | Re-verified at `3e76703ee352`: both `default 16w` runs time out at the `3,600 s` manifest limit (`TLCSailfish2`: `12,936 s` CPU / `23.4 GiB` RSS; `MC_HDiskSynod`: `55,398 s` CPU / `18.8 GiB` RSS). TLC also timed out at `7,200 s` on both `1w` and `16w` for both models. | Safety-only models where no automatic reduction applies (`Optimizations: none applicable`); raw state spaces exceed a 60-minute 16-worker budget (`MC_HDiskSynod` also executes mixed host regions). Require certified reductions or further throughput/memory improvements. |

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
