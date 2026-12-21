"""Launch ledger and coordinator authorization for cloud verifications.

The shared git common directory holds the launch ledger.  Every read/modify/
replace transaction takes ``harness.storage.file_lock`` on the sidecar lock
and publishes through ``harness.storage.atomic_json_replace`` (unique temporary,
fsync, atomic rename), so a crash cannot truncate the ledger or lose a
concurrent reservation (HARNESS-04).  Coordinator-only authorization
(``--grant``, ``--budget-override``, ``--prune-sg``) lives here as well.
"""
import contextlib
import json
import os
import subprocess
import time

from tlxlib import ROOT, git
from harness.storage import atomic_json_replace, file_lock
from cloud.config import AdmissionRefused, CloudStop, Interrupted, Cancelled, owner_tag, warning

def _resolve_git_path(path):
    return os.path.realpath(path if os.path.isabs(path) else os.path.join(ROOT, path))


def _is_bare_git_dir(common_dir, git_fn=git):
    try:
        return git_fn("--git-dir", common_dir, "rev-parse", "--is-bare-repository") == "true"
    except (OSError, subprocess.CalledProcessError):
        return False


def check_coordinator(coordinator_hub=False, *, git_fn=git):
    git_dir = _resolve_git_path(git_fn("rev-parse", "--git-dir"))
    common_dir = _resolve_git_path(git_fn("rev-parse", "--git-common-dir"))
    if git_dir == common_dir:
        return
    if coordinator_hub and _is_bare_git_dir(common_dir, git_fn):
        return
    if coordinator_hub:
        raise CloudStop(
            "--coordinator-hub is only valid when the shared git common directory is a bare repository; "
            "run coordinator operations from the main worktree instead",
            25,
        )
    raise CloudStop(
        "budget override/grant/security-group prune is coordinator-only (main worktree, or a linked worktree "
        "backed by a bare git common directory with --coordinator-hub); ask the coordinator for a grant "
        "(cloud_verify.py --grant OWNER --minutes M)",
        25,
    )


def check_override(reason, *, coordinator_hub=False, git_fn=git, warn=warning):
    if reason is None:
        return
    if not reason.strip():
        raise CloudStop("budget override needs a nonempty reason", 25)
    check_coordinator(coordinator_hub, git_fn=git_fn)
    warn("budget override: " + reason)


LAUNCH_STATUSES = ("reserved", "launched")
GRANT_WINDOW_SECS = 12 * 3600
# Estimated spend per owner (tencent/aliyun) in the window without a grant; a grant
# with --budget-cny adds its allowance to this (a coordinator grant's budget).
BASE_BUDGET_CNY = 5
# A launch longer than this needs a coordinator grant that names a heavy job (user decision
# 2026-10-08: a named heavy job may run past three hours; on-demand billing stays forbidden).
MAX_GRANT_MINUTES = 180
MAX_LONG_GRANT_MINUTES = 720
LONG_GRANT_HINT = ("long lane: this is a spot instance, so a reclaim is always possible - the run "
                   "copies each model's result back as it completes, so a reclaim loses only the "
                   "model in flight; the dead-man's switch still ends the instance at the limit")
MAX_GRANT_BUDGET_CNY = 30
MAX_SLOTS = 16

class LaunchLedger:
    """The common git directory serializes budget decisions across worktrees.

    Reserve before the API call, persist even after a crash, and retain unknown
    outcomes conservatively. A reservation the provider refused, that the local
    admission refused or that never reached the provider call does not use a
    launch, a grant or budget; its row stays as evidence.
    """
    def __init__(self, path=None):
        self.path = path or os.path.join(_resolve_git_path(git("rev-parse", "--git-common-dir")), "tlx-cloud-ledger.json")

    @contextlib.contextmanager
    def locked(self):
        with file_lock(self.path + ".lock"):
            try:
                with open(self.path) as source:
                    rows = json.load(source)
            except FileNotFoundError:
                rows = []
            except (ValueError, OSError) as e:
                raise CloudStop(f"budget ledger unreadable: {e}", 25) from e
            if not isinstance(rows, list) or any(not isinstance(row, dict) for row in rows):
                raise CloudStop("budget ledger is not a list of launch records", 25)
            yield rows

    def write(self, rows):
        atomic_json_replace(self.path, rows, indent=1)

    def usage(self, owner, rows):
        """The owner's rolling 12 h window: (launches used, spent CNY, cap CNY, extra grant CNY)."""
        cutoff = time.time() - GRANT_WINDOW_SECS
        recent = [row for row in rows if row.get("owner") == owner and row.get("time", 0) > cutoff]
        counted = [row for row in recent if not row.get("grant") and row.get("status") in LAUNCH_STATUSES]
        used = len(counted)
        spent = sum(row.get("estimated_cost", 0) for row in counted if row.get("provider") in ("tencent", "aliyun"))
        extra = sum(row.get("budget_cny", 0) for row in recent if row.get("grant"))
        return used, spent, BASE_BUDGET_CNY + extra, extra

    def recent_launches(self, owner, rows=None):
        if rows is None:
            with self.locked() as records:
                return self.recent_launches(owner, records)
        return self.usage(owner, rows)[0]

    def launch_report(self, owner, rows=None):
        """The owner's 12 h launch count and remaining estimated CNY budget."""
        if rows is None:
            with self.locked() as records:
                return self.launch_report(owner, records)
        used, spent, cap, extra = self.usage(owner, rows)
        remaining_cny = max(0.0, cap - spent)
        return (f"owner {owner}: {used} launch(es) in 12 h; "
                f"{remaining_cny:.2f} of {cap:g} CNY estimated budget remaining "
                f"({BASE_BUDGET_CNY:g} CNY base + {extra:g} CNY from grants, {spent:.2f} CNY used)")

    def check_grant_owner(self, owner, rows):
        """Resolve a local branch to the worker's portable tag, or retain a ledger owner."""
        try:
            git("check-ref-format", "refs/heads/" + owner)
            git("rev-parse", "--verify", "--end-of-options", "refs/heads/" + owner)
            return owner_tag(owner)
        except subprocess.CalledProcessError:
            if owner and any(row.get("owner") == owner for row in rows):
                return owner
            branches = git("for-each-ref", "--format=%(refname:short)", "refs/heads/").splitlines()
        candidates = [branch for branch in branches if branch.rsplit("/", 1)[-1] == owner]
        hint = "; use " + " or ".join("--grant " + branch for branch in candidates) if candidates else (
            "; use --grant <exact-local-branch> (git branch --list), or an owner already in the launch ledger")
        raise CloudStop(f"grant owner {owner!r} is neither a local branch nor a recorded ledger owner" + hint, 25)

    def grant(self, owner, reason, minutes=60, slots=None, budget_cny=None):
        """Coordinator-only: grant `owner` a longer-duration lane (`minutes`),
        a higher 12 h concurrency share (`slots`), and/or extra 12 h estimated-
        spend budget (`budget_cny`)."""
        if not 0 < minutes <= MAX_LONG_GRANT_MINUTES:
            raise CloudStop(f"grant --minutes must be between 1 and {MAX_LONG_GRANT_MINUTES}", 25)
        if minutes > MAX_GRANT_MINUTES and reason in ("", "coordinator grant"):
            raise CloudStop(f"grant --minutes above {MAX_GRANT_MINUTES} needs --reason naming the "
                            f"heavy job it is for", 25)
        if slots is not None and not 0 < slots <= MAX_SLOTS:
            raise CloudStop(f"grant --slots must be between 1 and {MAX_SLOTS}", 25)
        if budget_cny is not None and not 0 < budget_cny <= MAX_GRANT_BUDGET_CNY:
            raise CloudStop(f"grant --budget-cny must be between 0 and {MAX_GRANT_BUDGET_CNY}", 25)
        with self.locked() as rows:
            owner = self.check_grant_owner(owner, rows)
            row = {"owner": owner, "time": time.time(), "grant": 1, "minutes": minutes, "reason": reason, "status": "grant"}
            if slots is not None:
                row["slots"] = slots
            if budget_cny is not None:
                row["budget_cny"] = budget_cny
            rows.append(row)
            self.write(rows)
            return row

    @staticmethod
    def share(rows, owner, default, requested=None):
        """How many instances `owner` may run at the same time: the largest of
        `default`, `requested` (`--slots` on a launch), and the `slots` of its
        grants in the 12 h window."""
        cutoff = time.time() - GRANT_WINDOW_SECS
        values = [default] + [row.get("slots", 0) for row in rows
                              if row.get("owner") == owner and row.get("grant") and row.get("time", 0) > cutoff]
        if requested is not None:
            values.append(requested)
        return max(values)

    @staticmethod
    def extra_budget(rows, owner):
        """The CNY allowance of `owner`'s grants in the 12 h window (consumed or not)."""
        cutoff = time.time() - GRANT_WINDOW_SECS
        return sum(row.get("budget_cny", 0) for row in rows
                   if row.get("owner") == owner and row.get("grant") and row.get("time", 0) > cutoff)

    def available_grant(self, rows, owner, minutes):
        return next((row for row in rows if row.get("owner") == owner and row.get("grant")
                     and row.get("time", 0) > time.time() - GRANT_WINDOW_SECS
                     and "consumed_by" not in row and row.get("minutes", 60) >= minutes), None)

    def release(self, owner, when, instance):
        """Record that the instance of the reservation made at `when` is gone
        (terminated by its run): the admission stops counting it."""
        self.release_instances(lambda row: row.get("owner") == owner and row.get("time") == when
                               and row.get("instance") in (None, instance), instance)

    def release_dead_boot(self, owner, when, instance):
        """Record that the instance reserved at `when` launched but never
        answered ssh: released like any other instance, but the grant it
        consumed goes back to the owner and the row is charged only for the
        time it lived.

        The next offer of the same launch is a new `launch()` reservation, and
        `check` refuses a `>60`-minute launch without an unconsumed grant: a
        dead boot that kept its grant would turn the retry into exit 25 and
        leave the grant spent on a VM that never ran a job. The full
        `max_minutes` estimate would likewise count against the 12 h CNY cap
        for a launch that did nothing, so the row is re-estimated at the
        provider's minimum lifetime (or the time it actually lived, when
        longer). The row stays as evidence of the boot that failed."""
        with self.locked() as rows:
            row = next((r for r in rows if not r.get("grant") and not r.get("released")
                        and r.get("owner") == owner and r.get("time") == when
                        and r.get("instance") in (None, instance)), None)
            if row is None:
                return False
            row["released"] = time.time()
            if instance and not row.get("instance"):
                row["instance"] = instance
            row["dead_boot"] = True
            rate = row.get("price_per_min")
            if rate is not None:
                lived = max(0.0, row["released"] - row["time"]) / 60
                row["estimated_cost"] = min(row.get("estimated_cost") or 0.0,
                                            rate * max(lived, row.get("min_lifetime_minutes") or 0))
            for grant in rows:
                if grant.get("grant") and grant.get("consumed_by") == row["time"]:
                    del grant["consumed_by"]
                    row["grant_returned"] = True
                    break
            self.write(rows)
            return True

    def release_instances(self, match, instance=None):
        with self.locked() as rows:
            hit = False
            for row in rows:
                if not row.get("grant") and not row.get("released") and match(row):
                    row["released"] = time.time()
                    if instance and not row.get("instance"):
                        row["instance"] = instance
                    hit = True
            if hit:
                self.write(rows)

    def check(self, rows, owner, a, offer=None):
        if a.max_minutes <= 0:
            raise CloudStop("budget requires a positive --max-minutes", 25)
        if a.budget_override:
            return
        if a.max_minutes > 60 and self.available_grant(rows, owner, a.max_minutes) is None:
            raise CloudStop("budget requires --max-minutes between 1 and 60; ask the coordinator for a grant (cloud_verify.py --grant OWNER --minutes M)", 25)
        # A quota refusal is a stop condition, not a reason to try another region
        # (2026-10-07: a worker relaunched in a second region after one).
        # (A local admission refusal counts the whole account, not a region: no rule here.)
        if offer is not None:
            quota = [row for row in rows if row.get("owner") == owner and row.get("code") == 20 and not row.get("local")
                     and row.get("time", 0) > time.time() - 3600 and row.get("region") != offer.region]
            if quota:
                raise CloudStop(f"budget: {owner} had a quota refusal in {quota[-1].get('region')} within the hour; "
                                "do not work around it in another region (ask the coordinator)", 20)
        if offer and a.provider in ("tencent", "aliyun"):
            _, spent, cap, extra = self.usage(owner, rows)
            estimate = offer.price * max(a.max_minutes, getattr(a, "min_lifetime_minutes", 0)) / 60
            if spent + estimate > cap:
                raise CloudStop(f"budget: estimated 12 h cost {spent + estimate:.2f} CNY exceeds the {cap:g} CNY cap "
                                f"({BASE_BUDGET_CNY:g} CNY base + {extra:g} CNY from grants)", 25)
        if offer and offer.vcpus <= 0:
            raise CloudStop("budget: offer has no usable vCPU count", 25)
        if offer and offer.vcpus > 16 and not (
                a.allow_big and (a.tier == "full" or a.bench)):
            raise CloudStop("budget: more than 16 vCPU needs --full/--bench and --allow-big", 25)

    @contextlib.contextmanager
    def launch(self, owner, a, offer, admit=None):
        """Reserve a launch (under the ledger lock): the budget checks, then
        `admit(rows)` (an `Admission`; a refusal is recorded and raised as
        `AdmissionRefused` before anything is reserved), then the row. The body
        sets entry["api_called"] once the provider launch call is about to be
        made (`arm_checkpoint`); an exception before that, a provider refusal
        (stop codes 20-24) and a cancel leave a row that is no launch, and the
        grant it took is given back."""
        with self.locked() as rows:
            self.check(rows, owner, a, offer)
            now = time.time()
            admission = admit(rows) if admit else None
            if admission is not None and not admission.ok:
                rows.append({"owner": owner, "time": now, "instance": None, "type": offer.itype, "provider": a.provider,
                             "region": offer.region, "market": offer.market, "status": "refused", "code": admission.code,
                             "local": True, "admission": admission.record()})
                self.write(rows)
                raise AdmissionRefused(admission)
            # (price_per_min and min_lifetime_minutes let a dead-boot release
            # re-estimate the row to the time the instance actually lived.)
            entry = {"owner": owner, "time": now, "instance": None, "type": offer.itype,
                     "max_minutes": a.max_minutes, "estimated_cost": offer.price * max(a.max_minutes, getattr(a, "min_lifetime_minutes", 0)) / 60,
                     "price_per_min": offer.price / 60, "min_lifetime_minutes": getattr(a, "min_lifetime_minutes", 0),
                     "provider": a.provider, "region": offer.region, "market": offer.market, "override": a.budget_override,
                     "status": "reserved"}
            if admission is not None:
                entry["admission"] = admission.record()
            grant = self.available_grant(rows, owner, a.max_minutes) if a.max_minutes > 60 and not a.budget_override else None
            if grant is not None:
                grant["consumed_by"] = entry["time"]
                entry["grant_minutes"] = grant.get("minutes", 60)
            rows.append(entry)
            self.write(rows)
            try:
                yield entry
            except CloudStop as e:
                if e.code in (20, 21, 22, 23, 24) or not entry.get("api_called"):
                    entry["status"] = "refused"
                    entry["code"] = e.code
                raise
            except BaseException as e:
                if not entry.get("api_called"):
                    # Nothing reached the provider: a cancel or a local error is no launch.
                    entry["status"] = "cancelled" if isinstance(e, (Interrupted, KeyboardInterrupt)) else "refused"
                    entry["local"] = True
                raise
            finally:
                if entry["instance"]:
                    entry["status"] = "launched"
                if entry["status"] not in LAUNCH_STATUSES and grant is not None and grant.get("consumed_by") == entry["time"]:
                    # A refused or cancelled launch gives its grant back (2026-10-08: a
                    # refused launch consumed a coordinator grant; the row stays as evidence).
                    del grant["consumed_by"]
                    entry["grant_returned"] = True
                self.write(rows)


# --- Launch admission: the account's instance slots and the owner's share -------
