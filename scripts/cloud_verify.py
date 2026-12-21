#!/usr/bin/env python3
"""Run scripts/verify.py on a cloud spot machine (Linux; arm64 or x86_64).

usage:
  scripts/cloud_verify.py [REV] [--quick | --full] [--suites NAME,...] [--filter SUBSTR]
                          [--env K=V]... [--then "[REV] VERIFY.PY ARGS"]... [--fuzz-minutes M]
                          [--bench "BENCH.PY ARGS"]... [--bench-bin NAME=REV[:FEATURES]]...
                          [--oracle "CORPUS.PY ARGS"]...
                          [--provider aliyun|tencent|aws] [--arch arm64|x86_64] [--instance-type T]
                          [--region R] [--on-demand] [-j N] [--cc CC] [--rust-from auto|mirror|upload|upstream]
                          [--crates-from auto|mirror|vendor|upstream] [--ssh-proxy auto|none|HOST:PORT]
                          [--keep-instance] [--dry-run] [--list] [--cleanup] [--max-minutes N] [-v]
                          [--wait-quota MINUTES|auto] [--slots N] [--max-account-slots N] [--cancel]
                          [--coordinator-hub] [--grant OWNER --minutes M [--slots N] [--budget-cny X] [--reason TEXT]]

Launches one spot instance with the provider (default aliyun: Alibaba Cloud
ECS, see scripts/cloud/cloud_aliyun.py; tencent: Tencent Cloud CVM, see
scripts/cloud/cloud_tencent.py; aws: EC2, paused, see scripts/cloud/cloud_aws.py) at the
cheapest offer for the instance type(s) (--instance-type, or the provider's
defaults for --arch and the tier), installs packages and the Rust toolchain
pinned in rust-toolchain.toml, pushes commit REV (default HEAD) to a git
repository on the instance, copies the parts of third_party/ the tests read
(Examples without .git, community/*.tla, apalache, tlapm/library, external) and
corpus/out/ (the cached TLC oracle; no Java or TLC runs remotely, except for
the fuzz suites, see below), and runs
this tree's scripts/verify.py there with -j <vCPUs-1> (or -j N), streaming
its output. The results (summary.json and the per-suite logs) are copied to
target/verify/<time>-<rev>-<provider>[-x86_64]/, together with cloud.json
(instance, region, price, phase times, cost). What a still-running pass has
produced is copied back every 5 minutes (a reclaimed spot instance or the
dead-man's switch keeps the rest), and the final copy of a pass is a required
receipt: a transfer that cannot finish is retried with bounded backoff within
the time left and the run ends as an infrastructure failure (3) rather than
reporting success over a local copy that is known to be incomplete; summary.json
records the cutoff of the last successful copy as `fetched_at`.

More passes on the same instance (--then, repeatable): after the main run,
run verify.py again with each --then argument string in turn (shell words:
an optional REV first, default the main REV, then verify.py options such as
--suites, --env K=V, --cold-cache; the tier and -j are the main run's unless
the string names --quick/--full or -j). Each REV is pushed too. Results go
to then-<N>/ under the main result directory; the exit status is the worst
of all passes. One launch then covers several environment variants (e.g.
--then "--suites build,corpus-compile --env TLX_JIT=0") or an older
revision for a same-machine timing baseline. Pass a --max-minutes that
covers every pass.

Fuzz campaigns: the verify.py suites fuzz (in the full tier) and
fuzz-campaign compare tlx with TLC on generated specs, so when a pass selects
them Java 21 and the TLC jars are installed as in bench mode (and TLX_JAVA
is set). --fuzz-minutes M sets the campaign's duration (forwarded to the
main verify.py), e.g. --suites build,fuzz-campaign --fuzz-minutes 40
--max-minutes 60; its report, the failing specs and the minimized findings
come back with the logs (fuzz-campaign/ in the result directory).

Rust and crates in China mainland regions (crates.io and static.rust-lang.org
are slow or flaky from there): --rust-from mirror (rustup through rsproxy.cn)
or upload (the standalone tarball, downloaded here once into
~/.cache/tlx-cloud and copied up), --crates-from mirror (rsproxy.cn sparse
index) or vendor (`cargo vendor` here, copied up). `auto` is mirror in the
mainland and upstream elsewhere.

Safety rules (the account pays per second): each provider checks the
identity of its fixed profile (`tlx`) before anything else; every resource
is tagged Project=tlx (tlx-project=tlx on tencent, which reserves the key
Project); the instance is released in a `finally` (exceptions, Ctrl-C,
SIGTERM, SIGHUP) and also carries a dead-man's switch
(--max-minutes: a shutdown from the user data, plus AutoReleaseTime on aliyun,
self-termination with an instance CAM role on tencent (spot instances take
no ActionTimer; checked over ssh before the run) or the `terminate` shutdown
behavior on aws), so a lost local process cannot
leave it running. --keep-instance skips the local release (for debugging)
but not the dead-man's switch. At the end the provider lists the instances
still tagged Project=tlx in the regions used.

Bench mode (--bench, repeatable): instead of verify.py, run
scripts/bench.py on the instance with each --bench argument string in turn
(shell words, e.g. --bench "tlcbase --missing --collect" --bench "run
--tlc --repeat 3"), for benchmarks of record on a quiet machine. Java 21 is installed
for TLC and tla2tools.jar and community/modules.jar are uploaded; the TLC
-workers N cache that came with corpus/out is dropped (measured elsewhere);
this tree's bench.py and tlc.py are used. TLX_BENCH_MACHINE names the
instance (type, zone, spot price), recorded with the results. --bench-bin
NAME=REV[:FEATURES] (repeatable) also builds revision REV (with these
comma-separated cargo features of tlx-cli) into
target/bench-bins/NAME/tlx on the instance, for `bench.py ab`, e.g.
  --bench-bin nostats=HEAD:no-stats --bench "ab --bin default=target/release/tlx
  --bin nostats=target/bench-bins/nostats/tlx --models ... --repeat 10"
A before/after comparison on one instance is the same shape with a second
--bench pass, each naming its own binary, e.g. a coverage census of the
previous revision and of this tree on the same machine:
  --bench-bin before=HEAD~1 --bench "coverage --dynamic --bin target/bench-bins/before/tlx"
  --bench "coverage --dynamic --bin target/release/tlx"
Every --bench argument is validated here, before anything is built or
provisioned: its subcommand must be one the prelaunch smoke can run and its
options must parse with bench.py's own parser.
Everything under bench/ on the instance (history/*.json, ab outputs,
machine.txt), bench-tlc.json and the output (bench.out) are copied
to target/bench/<time>-<rev>-<provider>[-x86_64]/ with cloud.json, also
after a failed run; copy what should be committed into bench/ by hand. Pass
a --max-minutes that covers the whole run. Bench mode runs bench.py instead of
verify.py, so the main-pass selectors of verify.py are refused before the
launch: --suites cannot be combined with --bench, and
--oracle cannot be combined with --bench (run such a verify.py pass in a
second invocation). --then may be combined with --bench: those passes run
after the benchmark commands, on the same instance.

Oracle mode (--oracle, repeatable): before verify.py, run scripts/corpus.py
on the instance with each --oracle argument string, all at the same time
(shell words; share the CPUs out with -j and --tlc-workers,
e.g. --oracle "tlc --source external --tier medium,large -j 4 --tlc-workers
8 --timeout 10800"), to compute TLC oracles that take too long on the local
machine. Java 21 is installed and tla2tools.jar and community/modules.jar
are uploaded (as in bench mode); this tree's corpus.py and tlc.py are used.
The corpus/out/tlc*.json files of the instance come back to oracle/ under
the result directory (copy the ones you want into corpus/out/ by hand),
during the passes and at the end, also after a failed pass. verify.py runs
afterwards only when --suites is given (then with the fresh oracle files, e.g.
--suites corpus-ext-large), followed by the --then passes. The external corpora (third_party/external,
fetched by scripts/fetch-external.py) are uploaded in every mode.

--dry-run prints the plan without creating anything; without valid
credentials it prints what it can. --list only lists tagged instances;
--list --mine selects the current branch's owner tag, and --cleanup --mine
terminates only that owner's instances. All-owner cleanup requires --all.
The shared git ledger caps each branch at 5 CNY of estimated 12 h compute
spend (for tencent/aliyun; expandable with --grant --budget-cny) and 60 min
per launch (expandable with --grant --minutes); more than 16 vCPU needs
--full/--bench with --allow-big. Coordinator operations (--grant,
--budget-override, --prune-sg) require the main worktree, or --coordinator-hub
in a linked worktree whose shared git common directory is a bare repository.
The exit status is verify.py's (0 passed, 1 failed), 3 for infrastructure
failure, or a classified STOP code 20-25 (docs/cloud-verification.md).

Launch admission: before the launch call (atomically with the ledger
reservation) the run counts the account's instances (the provider's listing
of all regions plus the ledger's launches it cannot show yet) and refuses
locally, without a provider call, when the owner already runs its share
(the largest of default_share in the cloud config, --slots N on the launch,
and the --slots of a coordinator grant in the 12 h window) or the account's
spot_instance_quota (or --max-account-slots) is used up; on tencent the exact
request then goes to RunInstances as a dry run first, whose quota answer
also stops it before anything is created. --wait-quota MINUTES|auto waits
for a slot instead (same offer, read-only checks). Refused, cancelled and
never-sent launches cost no launch, grant or budget. A cancel (signal, or
--cancel from the same worktree) is checked after the preflights, while
waiting and immediately before the launch call.
"""

import argparse
import math
import os
import shlex
import signal
import subprocess
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cloud import setup
from cloud import ledger as cloud_ledger
from cloud import admission as cloud_admission
from cloud.session import Hooks, Session
from cloud.setup import env_proxy, sources, then_args, verify_args, verify_runs_tlc
from cloud.config import (
    AccountError, AdmissionRefused, Cancelled, CloudStop, InfraError, Interrupted,
    Offer, ProviderQuotaFull, ROOT, SkipOffer, SlotHolder, TERMINAL_STATES,
    cloud_limits, current_owner, git, log, mask_identity, owner_tag, rank_offers, warning, INFRA_FAIL,
)
from cloud.preflight import (
    clippy_preflight, local_toolchain, release_preflight, remote_clippy_needed,
)
from cloud.receipt import head_binary_needed, parse_bench_bin
from cloud.transport import (
    Machine, RetryClock, active_launch_leftovers, ensure_local_key, retry_network,
    terminate_until_gone,
)
from cloud.ledger import (
    BASE_BUDGET_CNY, GRANT_WINDOW_SECS, LAUNCH_STATUSES, LONG_GRANT_HINT,
    MAX_GRANT_BUDGET_CNY, MAX_GRANT_MINUTES, MAX_LONG_GRANT_MINUTES, MAX_SLOTS,
    LaunchLedger,
)
from cloud.admission import (
    ADMISSION_POLL_SECS, AUTO_WAIT_CAP_MIN, AUTO_WAIT_MARGIN_SECS, AUTO_WAIT_UNKNOWN_MIN,
    CANCEL_FILE, IN_FLIGHT_SECS, LISTING_LAG_SECS, Admission, Admitter, Cancel,
    admit, arm_checkpoint, holding, instance_machine, manage_instances, slot_view,
    spot_quota_refusal,
)

PROVIDERS = {"aliyun": "cloud.cloud_aliyun.AliyunProvider", "aws": "cloud.cloud_aws.AwsProvider", "tencent": "cloud.cloud_tencent.TencentProvider"}


def check_coordinator(coordinator_hub=False):
    """Coordinator authorization, using this entrypoint's patchable `git`."""
    cloud_ledger.check_coordinator(coordinator_hub, git_fn=git)


def check_override(reason, *, coordinator_hub=False):
    cloud_ledger.check_override(reason, coordinator_hub=coordinator_hub, git_fn=git, warn=warning)


def wait_for_quota(provider, offer, arch, minutes, ledger, owner, *, monotonic=None, sleep=None):
    """Compatibility wrapper so tests patching `cloud_verify.wait_for_quota` work."""
    return cloud_admission.wait_for_quota(provider, offer, arch, minutes, ledger, owner,
                                          monotonic=monotonic, sleep=sleep)


def launch_with_quota_wait(provider, machine, ips, fresh, a, ledger, owner, launched_ids, admitter=None, cancel=None):
    """Compatibility wrapper so tests patching `cloud_verify.wait_for_quota` work."""
    return cloud_admission.launch_with_quota_wait(
        provider, machine, ips, fresh, a, ledger, owner, launched_ids, admitter, cancel,
        wait_fn=wait_for_quota)


def prune_security_groups(provider, ledger, regions, *, coordinator_hub=False):
    """Compatibility wrapper using this entrypoint's patchable coordinator check."""
    return cloud_admission.prune_security_groups(
        provider, ledger, regions, coordinator_hub=coordinator_hub, authorize=check_coordinator)


def make_provider(name):
    mod, cls = PROVIDERS[name].rsplit(".", 1)
    return getattr(__import__(mod, fromlist=[cls]), cls)()


def parse_args(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("rev", nargs="?", default="HEAD")
    tier = ap.add_mutually_exclusive_group()
    tier.add_argument("--quick", dest="tier", action="store_const", const="quick")
    tier.add_argument("--full", dest="tier", action="store_const", const="full")
    ap.add_argument("--suites", default="")
    ap.add_argument("--filter", default="")
    ap.add_argument("--env", action="append", default=[], metavar="K=V",
                    help="forwarded to the remote verify.py --env (repeatable): environment for the tlx runs")
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--fuzz-minutes", type=float, default=None,
                    help="forwarded to the remote verify.py: duration of the fuzz-campaign suite")
    ap.add_argument("--then", action="append", default=[], metavar="ARGS",
                    help="after the main run, run verify.py again on the same instance with these arguments "
                    "(shell words: [REV] [--suites ...] [--env K=V]...; repeatable, in order; also after --bench, "
                    "where the benchmark commands run first)")
    ap.add_argument("--bench", action="append", default=[], metavar="ARGS",
                    help="bench mode: run scripts/bench.py ARGS remotely instead of verify.py (repeatable, in order)")
    ap.add_argument("--bench-bin", action="append", default=[], metavar="NAME=REV[:FEATURES]",
                    help="bench mode: also build REV (cargo features of tlx-cli) into target/bench-bins/NAME/tlx")
    ap.add_argument("--oracle", action="append", default=[], metavar="ARGS",
                    help="oracle mode: run scripts/corpus.py ARGS remotely first (repeatable, in order); "
                    "verify.py follows only with --suites")
    ap.add_argument("--provider", choices=sorted(PROVIDERS), default="aliyun")
    ap.add_argument("--arch", choices=["arm64", "x86_64"], help="default: the provider's (arm64; tencent: x86_64)")
    ap.add_argument("--instance-type", help="default: the provider's types for --arch (aliyun: ecs.c8y/g8y.4xlarge or "
                    "ecs.c8a/g8a.4xlarge, cheapest wins; tencent: SA5/SA9.4XLARGE32 (--quick) or SA9.16XLARGE128, "
                    "SA5.16XLARGE256, SA4.16XLARGE128 (--full) for x86_64, SR1 for arm64; aws: c7g.16xlarge or c7a.16xlarge)")
    ap.add_argument("--disk-gb", type=int, default=None,
                    help="system-disk size in GB (default: the provider's constant: tencent 512, sized for the "
                         "corpus; aliyun/aws 40). TLC's disk-backed state queue (and -metadir) is unbounded on a "
                         "large model: a run that dies with 'No space left on device' wants a larger --disk-gb")
    ap.add_argument("--region", help="aliyun: cn-hangzhou (default), cn-shanghai, cn-beijing, cn-hongkong, ap-northeast-1, "
                    "ap-southeast-1; tencent: ap-guangzhou and ap-shanghai (default: both), ap-beijing, ap-nanjing, "
                    "ap-chengdu, ap-hongkong, ap-singapore; aws: ap-northeast-1, ap-southeast-1 (default: both)")
    ap.add_argument("--on-demand", action="store_true",
                    help="tencent: also offer pay-as-you-go (POSTPAID_BY_HOUR) instances, tried after every spot offer")
    ap.add_argument("-j", "--jobs", type=int, help="verify.py -j (default: vCPUs - 1)")
    ap.add_argument("--toolchain", help="Rust toolchain (default: rust-toolchain.toml)")
    ap.add_argument("--rust-from", choices=["auto", "mirror", "upload", "upstream"], default="auto")
    ap.add_argument("--crates-from", choices=["auto", "mirror", "vendor", "upstream"], default="auto")
    ap.add_argument("--cc", default="clang", help="C compiler for generated code and C deps (default clang, as on macOS)")
    ap.add_argument("--keep-instance", action="store_true", help="do not release (the dead-man's switch still applies)")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--wait-quota", default="0", metavar="MINUTES|auto",
                    help="when the account's spot slots or your share are in use, wait up to MINUTES for one (read-only "
                    "listings; after a provider quota refusal, dry-runs of the same region/type), then launch once; "
                    f"auto: until the earliest recorded dead-man's switch of a blocking instance (at most {AUTO_WAIT_CAP_MIN} min)")
    ap.add_argument("--max-account-slots", type=int, metavar="N",
                    help="refuse a launch locally, before any provider call, while the account already runs N spot "
                         "instances (a tighter cap than the cloud config's spot_instance_quota; the listing is "
                         "account-wide, so concurrent launchers of the account stop together at N)")
    ap.add_argument("--list", action="store_true", help="list the instances tagged Project=tlx and exit")
    ap.add_argument("--mine", action="store_true", help="list/clean only instances owned by this git branch")
    ap.add_argument("--all", action="store_true", help="explicitly allow cleanup of every owner's instances")
    ap.add_argument("--allow-big", action="store_true", help="allow more than 16 vCPU for --full or --bench")
    ap.add_argument("--budget-override", metavar="REASON", help="coordinator-only budget exception, recorded in the ledger")
    ap.add_argument("--coordinator-hub", action="store_true",
                    help="authorize --grant, --budget-override, or --prune-sg from a linked worktree when the "
                         "shared git common directory is a bare repository")
    ap.add_argument("--grant", metavar="OWNER",
                    help="coordinator-only: grant OWNER (a branch) a longer launch lane (--minutes), a higher 12 h "
                         "concurrency share (--slots), and/or a larger 12 h estimated-spend cap (--budget-cny)")
    ap.add_argument("--minutes", type=int, help="with --grant: maximum minutes for its one long launch "
                    f"(1-{MAX_LONG_GRANT_MINUTES}, above {MAX_GRANT_MINUTES} only with --reason; default 60)")
    ap.add_argument("--reason", help="with --grant: why the grant is needed; required above "
                    f"{MAX_GRANT_MINUTES} minutes, where it must name the heavy job")
    ap.add_argument("--budget-cny", type=float, metavar="X", help="with --grant: raise OWNER's estimated 12 h spend cap by X CNY "
                    f"for the window (0-{MAX_GRANT_BUDGET_CNY}; default: the base {BASE_BUDGET_CNY} CNY only)")
    ap.add_argument("--slots", type=int, metavar="N",
                    help=f"maximum concurrent instances this owner may run (1-{MAX_SLOTS}; on a launch or --dry-run, "
                         "raises this invocation's share while remaining bounded by spot_instance_quota and "
                         "--max-account-slots; with --grant, persists a 12 h share grant for OWNER; default: the "
                         "provider's default_share in the cloud config, 1)")
    ap.add_argument("--cancel", action="store_true", help="cancel this worktree's running cloud_verify before it launches "
                    "(it stops at its next checkpoint: after the preflights, while waiting for a slot, before the launch call)")
    ap.add_argument("--prune-sg", action="store_true", help="coordinator-only: prune owner-tagged ssh rules, "
                    "only when the account has no tagged instances; requires --cleanup")
    ap.add_argument("--cleanup", action="store_true", help="terminate every instance tagged Project=tlx and exit")
    ap.add_argument("--ssh-proxy", help="HOST:PORT of an HTTP CONNECT proxy for ssh, 'none', or 'auto' (the https_proxy "
                    "of the environment); default: auto for aws, none for aliyun")
    ap.add_argument("--max-minutes", type=int, default=60, help="dead-man's switch: the instance shuts down / is released after this")
    ap.add_argument("-v", "--verbose", action="store_true", help="verify.py -v (stream all suite output)")
    a = ap.parse_args(argv)
    a.tier = a.tier or "quick"
    if a.disk_gb is not None and a.disk_gb < 20:
        ap.error("--disk-gb must be at least 20")
    if a.prune_sg and (not a.cleanup or a.mine or a.all or a.list or a.dry_run or a.grant or a.slots is not None):
        ap.error("--prune-sg requires --cleanup alone (no --mine/--all/--list/--dry-run/--grant/--slots); it never terminates instances")
    if a.coordinator_hub and not (a.grant or a.budget_override is not None or a.prune_sg):
        ap.error("--coordinator-hub requires --grant, --budget-override, or --prune-sg")
    if a.minutes is not None and (not a.grant or not 0 < a.minutes <= MAX_LONG_GRANT_MINUTES):
        ap.error(f"--minutes requires --grant and must be between 1 and {MAX_LONG_GRANT_MINUTES}")
    if a.reason is not None and not a.grant:
        ap.error("--reason requires --grant")
    if (a.minutes or 60) > MAX_GRANT_MINUTES and not a.reason:
        ap.error(f"--minutes above {MAX_GRANT_MINUTES} requires --reason naming the heavy job")
    if a.slots is not None and not 0 < a.slots <= MAX_SLOTS:
        ap.error(f"--slots must be between 1 and {MAX_SLOTS}")
    if a.budget_cny is not None and (not a.grant or not 0 < a.budget_cny <= MAX_GRANT_BUDGET_CNY):
        ap.error(f"--budget-cny requires --grant and must be between 0 and {MAX_GRANT_BUDGET_CNY}")
    a.wait_auto = a.wait_quota == "auto"
    try:
        a.wait_quota = float(AUTO_WAIT_CAP_MIN if a.wait_auto else a.wait_quota)
    except ValueError:
        ap.error("--wait-quota must be a number of minutes or auto")
    if not math.isfinite(a.wait_quota) or a.wait_quota < 0:
        ap.error("--wait-quota must be finite and nonnegative")
    if a.mine and a.all:
        ap.error("--mine and --all are mutually exclusive")
    if (a.mine or a.all) and not (a.list or a.cleanup):
        ap.error("--mine/--all needs --list or --cleanup")
    if a.max_account_slots is not None and a.max_account_slots < 1:
        ap.error("--max-account-slots must be at least 1")
    if a.bench_bin and not a.bench:
        ap.error("--bench-bin needs --bench")
    if a.oracle and a.bench:
        ap.error("--oracle cannot be combined with --bench")
    if a.suites and a.bench:
        ap.error("--suites cannot be combined with --bench: bench mode runs bench.py instead of verify.py, "
                 "so --suites would be ignored; drop one of them, or run the suites in a second invocation")
    try:
        a.bench_bins = [parse_bench_bin(b) for b in a.bench_bin]
    except ValueError as e:
        ap.error(str(e))
    # Every --bench argument is validated here, before anything local is built:
    # the subcommand the prelaunch smoke can run, its options through bench.py's
    # own parser (whose single owner is benchmarking/cli.py - a preflight that
    # rebuilt the subparser by hand missed the flags bench.py adds to every
    # subcommand and refused `profile --models A --deadline-min 5`, which
    # bench.py itself accepts, HARNESS-02), and profile model IDs resolved
    # without building a binary or executing a model (H-03 item 8).
    if not (a.list or a.cleanup):
        check_bench_commands(a.bench, ap)
    for pair in a.env:
        if "=" not in pair or not pair.split("=", 1)[0]:
            ap.error(f"--env expects K=V, got {pair!r}")
    return a


def check_bench_commands(commands, ap):
    """Refuse a ``--bench`` argument the launch could not run, at the selector stage.

    ``benchmarking.bench_smoke.preflight`` is what executes the command, but before it looks
    at the subcommand it brings ``target/release/tlx`` up to date (and, for a
    coverage census, runs a workspace Clippy). A typo such as
    ``--bench "repr_check --oracle"`` was therefore refused as "prelaunch bench
    smoke refused" only after minutes of local work, and after the launcher had
    already been chosen (H-03 item 8). The judgement is the same one, moved to
    where a selector error belongs: the subcommand set is bench_smoke's own
    (``MEASURE_COMMANDS`` - the smoke's authority, never a second copy), and
    every other option is parsed by bench.py's own parser, the parser that will
    execute it (HARNESS-02). ``profile`` model ids are resolved here too, as
    before provisioning.

    Raises through ``ap.error``: the refusal is a selector refusal, so it prints
    like every other one and exits 2.
    """
    import contextlib
    import io
    from benchmarking.bench_smoke import MEASURE_COMMANDS
    for command in commands:
        words = shlex.split(command)
        if not words:
            ap.error("--bench command is empty")
        if words[0] == "profile":
            from benchmarking import bench_profile
            from benchmarking import cli as bench_cli
            _, options = bench_cli.parse_args(words, prog=f"bench.py {words[0]}")
            bench_profile.resolve([m.strip() for m in options.models.split(",") if m.strip()])
            continue
        if words[0] not in MEASURE_COMMANDS:
            ap.error(f"--bench {words[0]!r} is not a benchmark the prelaunch smoke can run: "
                     + ", ".join(sorted(MEASURE_COMMANDS)))
        if words[0] != "coverage":
            # `coverage` is forwarded to coverage.py by bench.py before parsing;
            # every other measure command is bench.py's own subparser. Its own
            # error text is kept (the tail of it) and re-raised through this
            # parser, so the refusal is a selector refusal with the cause in it.
            from benchmarking import cli as bench_cli
            captured = io.StringIO()
            try:
                with contextlib.redirect_stderr(captured):
                    bench_cli.parse_args(words, prog=f"bench.py {words[0]}")
            except SystemExit:
                reason = " ".join(captured.getvalue().split())
                ap.error(f"--bench {command!r} is refused by bench.py's own parser: {reason[-400:]}")


def main():
    try:
        return run(parse_args())
    except CloudStop as e:
        log(str(e))
        return e.code
    except Interrupted as e:
        # (Raised before the launch phase: that phase handles its own.)
        log(f"STOP: interrupted ({e}); nothing launched")
        return INFRA_FAIL
    except Exception as e:
        error = CloudStop(f"infrastructure failure: {type(e).__name__}: {e}")
        log(str(error))
        return error.code


def run(a):
    if a.cancel:
        log(f"cancel requested ({Cancel.request()}): a cloud_verify of this worktree stops before its next launch call")
        return 0
    cancel = Cancel()

    def on_signal(signum, _frame):
        cancel.set(f"signal {signum}")
        raise Interrupted(f"signal {signum}")
    # From the start, not only once the launch phase begins (2026-10-08: a cancel
    # during the local preflight still provisioned an instance; a background
    # run inherits an ignored SIGINT unless it installs its own handler).
    previous = {}
    if threading.current_thread() is threading.main_thread():
        previous = {s: signal.signal(s, on_signal) for s in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)}
    try:
        return run_checked(a, cancel)
    finally:
        for s, handler in previous.items():
            signal.signal(s, handler)


def run_checked(a, cancel):
    """The preflights, the plan, and then the session that executes it.

    Everything up to the plan is this entrypoint's own policy -- who owns the
    launch, whether the budget allows it, whether the tree would even build
    remotely -- and it happens before anything is provisioned. The plan states
    what will be launched; from there `cloud/session.py` owns the run and its
    single cleanup.
    """
    owner = current_owner() if a.mine or not (a.list or a.cleanup or a.grant) else None
    check_override(a.budget_override, coordinator_hub=a.coordinator_hub)
    if a.prune_sg:
        check_coordinator(a.coordinator_hub)
    if a.grant:
        check_coordinator(a.coordinator_hub)
        ledger = LaunchLedger()
        row = ledger.grant(a.grant, a.reason or a.budget_override or "coordinator grant",
                           minutes=a.minutes or 60, slots=a.slots, budget_cny=a.budget_cny)
        if (a.minutes or 60) > MAX_GRANT_MINUTES:
            log(LONG_GRANT_HINT)
        log(f"granted {row['minutes']} min lane to {row['owner']}"
            + (f" with a share of {a.slots} concurrent instance(s)" if a.slots else "")
            + (f" and {a.budget_cny:.2f} CNY more estimated spend" if a.budget_cny else "")
            + f" ({ledger.launch_report(row['owner'])})")
        return 0
    if a.cleanup and not (a.mine or a.all or getattr(a, "prune_sg", False)):
        raise CloudStop("cleanup without --mine requires explicit --all", 25)
    ledger = LaunchLedger()
    if a.prune_sg:
        provider = make_provider(a.provider)
        log(f"{a.provider}: {mask_identity(provider.check_account())}")
        regions = [a.region] if a.region else provider.all_regions
        if any(r not in provider.all_regions for r in regions):
            raise CloudStop("unknown prune region", 25)
        return prune_security_groups(provider, ledger, regions, coordinator_hub=a.coordinator_hub)
    if not (a.list or a.cleanup):
        with ledger.locked() as rows:
            ledger.check(rows, owner, a)
            log(ledger.launch_report(owner, rows))
    if a.bench and not (a.list or a.cleanup):
        # A release binary the bench smoke would refuse (stale or missing) is
        # built here, once, before anything is provisioned: the smoke's own
        # freshness guard builds too, but it ignores the build's exit status and
        # stops with "still older than ... after cargo build --release", which
        # names no cause (2026-10-10).
        ok, note = release_preflight(dry_run=a.dry_run)
        if not ok:
            raise CloudStop(f"prelaunch release build refused: {note}", 23)
        log(note)
        from benchmarking.bench_smoke import preflight
        try:
            preflight(a.bench)
        except (ValueError, OSError, subprocess.SubprocessError) as error:
            raise CloudStop(f"prelaunch bench smoke refused: {error}", 23) from error
    provider = make_provider(a.provider)
    provider.owner = owner
    if a.disk_gb is not None:
        provider.disk_gb = a.disk_gb
    a.min_lifetime_minutes = provider.min_lifetime_minutes
    a.arch = a.arch or getattr(provider, "default_arch", "arm64")
    if a.on_demand:
        if not getattr(provider, "supports_on_demand", False):
            raise CloudStop(f"cloud_verify: --on-demand is not supported with --provider {a.provider}")
        provider.on_demand = True
    if a.region and a.region not in provider.all_regions:
        raise CloudStop(f"cloud_verify: --region {a.region} is not one of {', '.join(provider.all_regions)} ({a.provider})")
    regions = [a.region] if a.region else provider.default_regions
    types = [a.instance_type] if a.instance_type else provider.default_types(a.arch, a.tier)
    toolchain = a.toolchain or local_toolchain()
    ssh_proxy = a.ssh_proxy or provider.default_ssh_proxy
    proxy = env_proxy() if ssh_proxy == "auto" else (None if ssh_proxy == "none" else ssh_proxy)

    sha = git("rev-parse", "--verify", a.rev + "^{commit}")
    label = git("rev-parse", "--short", sha)
    bins = [(n, git("rev-parse", "--verify", r + "^{commit}"), f) for n, r, f in a.bench_bins]
    resolve = lambda r: git("rev-parse", "--verify", r + "^{commit}")
    then_shas = [then_args(a, t, sha, resolve, 0)[0] for t in a.then]

    # A launch the remote build suite would reject on Clippy is refused here,
    # before an instance is provisioned (2026-10-08: a lint error consumed a
    # launch): the same all-targets Clippy, or the full-scope merge_gate marker
    # of the same tree, which already ran it.
    ran_clippy = False
    if not (a.list or a.cleanup):
        # (Not for --list/--cleanup: they launch nothing, and a listing ran a
        # whole Clippy build on the shared machine, 2026-10-08.)
        ok, note, ran_clippy = clippy_preflight(ROOT, rev=sha, dry_run=a.dry_run)
        if not ok:
            raise CloudStop(f"prelaunch clippy refused: {note}", 23)
        log(note)
        cancel.check("asking the provider for offers")

    # (Masked: identity lines end up in transcripts and logs.)
    log(f"{a.provider}: {mask_identity(provider.check_account())}")
    limits = cloud_limits(a.provider)

    def admitter_for(market, share):
        return Admitter(provider, a.provider, owner, market, limits, share, a.wait_quota, a.wait_auto, cancel,
                        account_cap=a.max_account_slots)

    if a.list or a.cleanup:
        def summary():
            me = owner or current_owner(required=False)
            view = slot_view(provider)
            with ledger.locked() as rows:
                decision = admit(view, rows, me, a.provider, "spot", limits["spot_instance_quota"],
                                 ledger.share(rows, me, limits["default_share"], a.slots) if me else None,
                                 account_cap=a.max_account_slots)
            log(decision.line() if me else decision.line().split(" (yours")[0])
            log(f"slots by owner: {decision.by_owner()}")
        released = lambda iids: ledger.release_instances(lambda row: row.get("instance") in iids)
        return manage_instances(provider, a, owner, summary=summary, released=released)

    cands = rank_offers(provider.offers(types, a.arch, regions))
    if not cands:
        raise CloudStop(f"cloud_verify: no spot offers for {', '.join(types)} in {', '.join(regions)}")
    best = cands[0]
    for line in setup.offer_lines(cands, provider.currency):
        log(line)
    with ledger.locked() as rows:
        ledger.check(rows, owner, a, best)
        # A coordinator's budget override is also exempt from the share (the account quota still applies).
        share = None if a.budget_override else ledger.share(rows, owner, limits["default_share"], a.slots)
    jobs = a.jobs or max(1, best.vcpus - 1)
    rust, crates = sources(provider, best.region, a.rust_from, a.crates_from)
    plan = setup.Plan(a=a, provider=provider, owner=owner, ledger=ledger, admitter=admitter_for(best.market, share),
                      offers=cands, jobs=jobs, sha=sha, label=label, bins=bins, then_shas=then_shas,
                      resolve=resolve, vargs=verify_args(a, sha, jobs), rust=rust, crates=crates, toolchain=toolchain,
                      proxy=proxy, local_dir=setup.local_dir(a, provider, label), types=types, tlc=verify_runs_tlc(a),
                      # The bench driver builds the uploaded revision only if a
                      # --bench command runs its binary, and runs Clippy only if
                      # this machine's preflight did not already cover the tree.
                      skip_head_build=not head_binary_needed(a.bench),
                      skip_remote_clippy=not remote_clippy_needed(ran_clippy))
    log(plan.description())
    if a.dry_run:
        setup.dry_run(a, best, provider, plan.admitter, ledger)
        return 0
    return Session(a, plan, cancel, Hooks(launch=launch_with_quota_wait, key=ensure_local_key)).run()


if __name__ == "__main__":
    sys.exit(main())
