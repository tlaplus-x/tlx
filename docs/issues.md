# Open issues

This document tracks unresolved work. Fixed defects are removed; their changes and regression
coverage remain in Git history and the relevant design and testing documentation. Documented
TLC compatibility differences are tracked in
[compat.md](compat.md#3-documented-differences).
[bench/README.md](../bench/README.md#frozen-snapshot-provenance) preserves the initial snapshot's
provenance and historical failures. Fixes and later validation do not rewrite that frozen baseline.

## Full-model validation and performance follow-up

The following configurations in `bench/suite.json` remain open after `SA5.4XLARGE32` (16 vCPU,
32 GiB RAM, isolated cache, revisions `3e76703ee352`, `8319e5b91781`, `87ba9e70`, and `2ee34f0b`) verification. Timeouts and memory-limit exits
are recorded as diagnostic bounds, never as completed timings. The
[frozen observations](../bench/README.md#timeout-observations-at-the-freeze-point) retain the
original limits and TLC results.

| Configuration | Verified `SA5.4XLARGE32` observation (`3e76703ee352` / `8319e5b91781` / `87ba9e70` / `2ee34f0b`) | Primary bottleneck / remaining work |
|---|---|---|
| `NanoBlockchain/MCNanoLarge` | Re-verified at `2ee34f0b`: `default 1w` still times out at the `600 s` manifest limit during its warm-up (`600.5 s` CPU, `5.31 GiB` peak RSS); `default 16w` remains complete at `19.15 s` median (`20,415,627` distinct states, `6.17 GiB` peak RSS) with certified `Aut(PrivateKey, PublicKey, Node; order 2) × Permutations(Hash)` symmetry. | Single-worker execution exceeds the `600 s` manifest limit despite the state reduction; investigate single-worker compiled throughput or calibrate the manifest limit. |
| `ext/alpha-zk/MC_tlx_Zab_new_big` | Re-verified at `2ee34f0b`: `default 16w` now has a complete 3-sample record — median `966.70 s` (`14,740.08 s` median CPU, `15.98 GiB` median peak RSS), `87,116,628` distinct states (`196,393,296` generated, depth `74`), with the composed unobserved-state projection and certified `SYMMETRY` reduction. `default 1w` still times out at the `1,800 s` manifest limit during its warm-up (`1,801.4 s` CPU, `15.26 GiB` peak RSS). TLC timed out at `360 s` on `1w` and `16w`. | `16w` is complete; `default 1w` still requires single-worker throughput gains. |
| `ewd998/EWD998` | Re-verified at `2ee34f0b`: `default 16w -maxmem 16G` completed both safety and liveness over all `248,006,200` distinct states (`2,696,907,118` generated, depth `104`) with a full 3-sample record: warm-up `1,477.52 s`; timed samples `1,699.65` / `1,700.59` / `1,371.23 s`, median `1,699.65 s`, median CPU `5,142.61 s`, median peak RSS `21,557 MiB` (`21.05 GiB`). `default 1w -maxmem 16G` still times out at the `3,600 s` manifest limit during its warm-up (`3,403.8 s` CPU, `17.60 GiB` peak RSS). TLC timed out at `7,200 s` on `1w` and `1,800 s` on `16w`. | `default 1w -maxmem 16G` still exceeds the `3,600 s` manifest limit; continue reducing liveness/search wall time. |
| `byzpaxos/BPConProof` | Re-verified at `2ee34f0b`: both `default 16w` (`23,551.8 s` CPU, `26.00 GiB` peak RSS) and `default 1w` (`1,806.9 s` CPU, `17.25 GiB` peak RSS) time out at the `1,800 s` manifest limit. TLC timed out at `3,600 s` (`1w`) and `7,200 s` (`16w`). | Equivariant reduction eliminated the `16w` OOM, but total unreduced/post-symmetry state-space work still exceeds `1,800 s` on `16w` and `1w`. |
| `ext/etcd-raft/Traceetcdraft` | Re-verified at `2ee34f0b`: both `default 1w` (`300.0 s` CPU, `625.1 MiB` RSS) and `-tlc 1w` (`300.1 s` CPU, `627.5 MiB` RSS) still time out at `300 s`. TLC timed out at `360 s` (1w) and fails `ASSUME TLCGet("config").worker = 1` on 16w. | Even after `77481b0` (read-only `NdJsonDeserialize`/`IOEnv` trace folding and path-memoized `CSVRecords`), trace validation of the full `example.ndjson` exceeds the `300 s` manifest limit; requires further trace-step evaluation speedup. |
| `ext/etcd-raft/MCetcdraft_3s_t2` | Re-verified at `2ee34f0b`: `default 1w` (`~496–504 s` wall, `~30,550 MiB` RSS) and `-tlc 1w` (`~493–502 s` wall, `~30,560 MiB` RSS) are OOM-killed with no verdict; `default 16w` is OOM-killed at `~141–255 s` wall (`~30,580 MiB` RSS); `-tlc 16w` is OOM-killed in warm-up and its first repeat (`~135–537 s`, `~30,560 MiB` RSS) and then hits a `600 s` sample timeout. TLC timed out at `360 s` (1w and 16w). | At `2ee34f0b`, host RAM exhaustion at `~30.5 GiB` RSS now affects `1w` as well as `16w`; remaining bottlenecks are state memory footprint, host regions, and layout restarts. |
| `ext/etcd-raft/MCetcdraft_4s_t3_reconfig` | Re-verified at `2ee34f0b`: both `default 16w` (`~133–200 s` wall, `~30,550 MiB` RSS) and `default 1w` (`~704–709 s` wall, `~30,520 MiB` RSS) are OOM-killed with no verdict at `~30.5 GiB` peak RSS on the 32 GiB host. TLC timed out at `360 s` (`1w` and `16w`). | Higher throughput after `5256eba` still reaches host RAM exhaustion before the `1,800 s` timeout; remaining bottlenecks are state memory footprint, host regions, and re-encoding. |
| `ext/elastic/consensus` | Re-verified at `2ee34f0b`: both `default 16w` (`27,887.5 s` CPU, `17.56 GiB` peak RSS) and `default 1w` (`1,802.5 s` CPU, `15.26 GiB` peak RSS) time out at the `1,800 s` manifest limit. TLC timed out at `360 s` (`1w` and `16w`). | Remaining cost is symmetry fingerprinting, layout misses, host regions, and mixed/interpreted hot actions exceeding the `1,800 s` manifest limit. |
| `ext/zookeeper/FastLeaderElection_medium` | Re-verified at `2ee34f0b`: `default 1w` times out at `1,800 s` (`1,812.5 s` CPU, `17.32 GiB` peak RSS); `default 16w` times out at `1,800 s` (`20,478.3 s` CPU, `23.48 GiB` peak RSS). TLC timed out at `360 s` (1w and 16w). | Even after `e6011ff` (native `Seq` recursion and static union element seeds), both `1w` and `16w` exceed `1,800 s`; remaining bottlenecks are fingerprinting, encode/decode, and state-space throughput. |
| `c1cs/c1cs`, `dag-consensus/TLCSailfish2`, `detector_chan96/EnvironmentController`, `diskpaxos/MC_HDiskSynod` | Re-verified at `2ee34f0b`: all four `default 16w` runs time out at the `3,600 s` manifest limit (`c1cs`: `26,763.6 s` CPU / `21.32 GiB` RSS; `TLCSailfish2`: `50,898.1 s` CPU / `19.55 GiB` RSS; `EnvironmentController`: `44,203.3 s` CPU / `10.19 GiB` RSS; `MC_HDiskSynod`: `56,090.3 s` CPU / `17.76 GiB` RSS). TLC also timed out at `7,200 s` on both `1w` and `16w` for all four. | No automatic reduction applies (`Optimizations: none applicable`); raw state spaces exceed a 60-minute 16-worker budget (`c1cs` and `MC_HDiskSynod` also execute mixed host regions; `c1cs` and `EnvironmentController` retain liveness archives). Require either certified reductions or bounded representative configurations. |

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
