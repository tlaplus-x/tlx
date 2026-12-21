"""Launch admission, waiting, cancellation, lifecycle management and prune.

One owner for the account-wide slot/share admission (``Admission``,
``Admitter``), the admission/wait/launch loop, the cancel flag/checkpoints,
instance listing/cleanup, and the coordinator-only security-group prune.
Uses the shared ``cloud.transport`` clock/retry/machine and ``cloud.ledger``
for reservations and authorization.
"""
import dataclasses
import os
import time

from tlxlib import git
from cloud.config import (
    AdmissionRefused, Cancelled, CloudStop, INFRA_FAIL, Offer, ProviderQuotaFull, SkipOffer,
    SlotHolder, TERMINAL_STATES, log, warning,
)
from cloud.transport import Machine, RetryClock, retry_network, terminate_until_gone
from cloud.ledger import LAUNCH_STATUSES, MAX_SLOTS, check_coordinator

# A reservation without an instance id counts for this long (RunInstances
# answers in seconds; a crashed process's instance shows in the provider's
# listing after that).
IN_FLIGHT_SECS = 600
# A recorded instance missing from a listing taken up to this long after its
# launch still counts (the listing may not show it yet).
LISTING_LAG_SECS = 180
# Re-listing interval while waiting for a slot (read-only listings, no launch call).
ADMISSION_POLL_SECS = (60, 120, 240)
# --wait-quota auto: until the earliest recorded dead-man's deadline of a
# blocking instance plus this margin, at most AUTO_WAIT_CAP_MIN (60 when no
# deadline is known).
AUTO_WAIT_MARGIN_SECS = 120
AUTO_WAIT_CAP_MIN = 180
AUTO_WAIT_UNKNOWN_MIN = 60


@dataclasses.dataclass
class Admission:
    """The admission decision for one launch, from the provider's listing and the ledger."""
    ok: bool
    in_use: int              # the account's spot instances (every owner, untagged ones included)
    quota: int | None        # the account's spot instance quota (cloud.json), None when not configured
    yours: int               # the owner's active instances (any market)
    share: int               # how many the owner may run at the same time
    holders: list
    code: int = 0
    reason: str = ""
    next_free: float | None = None   # earliest recorded dead-man's deadline among the blocking instances

    def line(self):
        head = (f"{self.in_use} of {self.quota} account spot slots in use" if self.quota is not None
                else f"{self.in_use} spot instances in use (no account quota configured)")
        return f"{head} (yours {self.yours}, share {self.share})"

    def by_owner(self):
        counts = {}
        for h in self.holders:
            counts[h.owner] = counts.get(h.owner, 0) + 1
        return ", ".join(f"{o} {n}" for o, n in sorted(counts.items(), key=lambda kv: (-kv[1], str(kv[0])))) or "none"

    def record(self):
        return {"in_use": self.in_use, "quota": self.quota, "yours": self.yours, "share": self.share,
                "holders": [{"owner": h.owner, "state": h.state, "source": h.source, "market": h.market} for h in self.holders]}


def slot_view(provider):
    """(holders, listed_at): the provider's view of the account's instances in
    all its regions (`slot_holders`; providers without it: the tagged
    instances, owners from a second, owner-filtered listing)."""
    listed_at = time.time()
    if hasattr(provider, "slot_holders"):
        return retry_network(lambda: provider.slot_holders(provider.all_regions), "list the account's instances"), listed_at
    every = retry_network(lambda: provider.leftovers(provider.all_regions), "list tagged instances")
    mine = {iid for _, iid, _ in retry_network(lambda: provider.leftovers(provider.all_regions, owner=provider.owner),
                                               "list owned instances")} if provider.owner else set()
    return [SlotHolder(r, iid, state, provider.owner if iid in mine else "(other)") for r, iid, state in every], listed_at


def holding(state):
    """Whether an instance in `state` runs for its owner (the share); every
    listed state, terminating ones included, holds account quota."""
    return state.lower() not in TERMINAL_STATES and state.upper() != "LAUNCH_FAILED"


def admit(view, rows, owner, provider_name, market, quota, share, now=None, account_cap=None):
    """The `Admission` of one more `market` instance for `owner`: the
    provider's listing plus the ledger's launches it cannot show yet
    (reservations in flight, instances launched after the listing). The
    account check applies to spot launches under the smaller of the configured
    `quota` and the launcher's own `account_cap` (`--max-account-slots`); the
    share applies to every launch (share None: none, a budget override)."""
    now = time.time() if now is None else now
    # A wave of concurrent launchers of one account honours both caps together:
    # the listing every launcher reads is account-wide.
    caps = [(value, name) for value, name in ((quota, "the cloud config's spot_instance_quota"),
                                              (account_cap, "--max-account-slots")) if value is not None]
    quota, cap_from = min(caps, key=lambda pair: pair[0]) if caps else (None, "")
    holders, listed_at = view
    holders = list(holders)
    listed = {h.id for h in holders if h.id}
    deadlines = {}
    for row in rows:
        if (row.get("grant") or row.get("provider") != provider_name or row.get("status") not in LAUNCH_STATUSES
                or row.get("released")):
            continue
        t, iid = row.get("time", 0), row.get("instance")
        due = t + row.get("max_minutes", 60) * 60
        if iid in listed:
            deadlines[iid] = due
        elif iid is None and t > now - IN_FLIGHT_SECS:
            holders.append(SlotHolder(row.get("region", "?"), None, "in flight", row.get("owner"),
                                      row.get("market", "spot"), due, "ledger"))
        elif iid and t > listed_at - LISTING_LAG_SECS:
            holders.append(SlotHolder(row.get("region", "?"), iid, "just launched", row.get("owner"),
                                      row.get("market", "spot"), due, "ledger"))
    for h in holders:
        if h.deadline is None and h.id in deadlines:
            h.deadline = deadlines[h.id]
    spot = [h for h in holders if h.market == "spot"]
    mine = [h for h in holders if h.owner == owner and holding(h.state)]
    a = Admission(True, len(spot), quota, len(mine), share if share is not None else MAX_SLOTS, holders)

    def due(blocking):
        known = [h.deadline for h in blocking if h.deadline]
        return min(known) if known else None
    if share is not None and len(mine) >= share:
        a.ok, a.code, a.next_free = False, 25, due(mine)
        a.reason = (f"admission: {owner} already runs {len(mine)} instance(s), its share is {share} ({a.line()}); "
                    "nothing was sent to the provider. Wait for your instance (--wait-quota MINUTES|auto) or raise "
                    "your concurrency share with --slots N (bounded by the account spot quota)")
    elif market == "spot" and quota is not None and len(spot) >= quota:
        a.ok, a.code, a.next_free = False, 20, due(spot)
        a.reason = (f"admission: the account's spot quota is full: {a.line()}; held by {a.by_owner()}; "
                    f"the cap is {quota} from {cap_from}; "
                    "nothing was sent to the provider. Wait (--wait-quota MINUTES|auto) -- never switch region, "
                    "instance type or provider to get around it")
    if not a.ok and a.next_free:
        a.reason += f"; the earliest recorded dead-man's switch ends one by {time.strftime('%H:%M', time.localtime(a.next_free))}"
    return a


class Admitter:
    """Admission of the launches of one run: lists, decides under the ledger
    lock (`LaunchLedger.launch(admit=...)`), and waits for a slot within the
    --wait-quota budget with read-only listings only."""

    def __init__(self, provider, provider_name, owner, market, limits, share, wait_minutes, wait_auto, cancel=None,
                 *, account_cap=None, monotonic=None, sleep=None, view=None):
        self.provider, self.provider_name, self.owner, self.market = provider, provider_name, owner, market
        self.quota, self.share = limits.get("spot_instance_quota"), share
        self.account_cap = account_cap
        self.wait_minutes, self.wait_auto, self.cancel = wait_minutes, wait_auto, cancel
        self.clock = RetryClock(monotonic, sleep)
        self.view_fn = view or (lambda: slot_view(provider))
        self.until = None
        self.polls = 0
        self.last = None

    def decide(self, view, rows):
        self.last = admit(view, rows, self.owner, self.provider_name, self.market, self.quota, self.share,
                          account_cap=self.account_cap)
        log(self.last.line() + ("" if self.last.ok else " -- refused locally"))
        return self.last

    def budget_minutes(self, decision=None):
        """The --wait-quota budget; `auto` follows the ledger's deadlines."""
        if not self.wait_auto:
            return self.wait_minutes
        decision = decision or self.last
        if decision is None or not decision.next_free:
            return AUTO_WAIT_UNKNOWN_MIN
        return max(1.0, min(AUTO_WAIT_CAP_MIN, (decision.next_free + AUTO_WAIT_MARGIN_SECS - time.time()) / 60))

    def wait(self, refusal):
        """After a local refusal: sleep one poll interval if the budget allows
        (the caller lists and decides again), else raise the refusal."""
        if self.until is None:
            minutes = self.budget_minutes(refusal.admission)
            if minutes <= 0:
                raise refusal
            self.until = self.clock.now() + minutes * 60
            log(f"admission wait: up to {minutes:g} min for a slot (same region and type; read-only listings)")
        remaining = self.until - self.clock.now()
        if remaining <= 0:
            raise CloudStop(f"admission wait expired: {refusal.admission.reason}", refusal.code) from refusal
        delay = min(ADMISSION_POLL_SECS[min(self.polls, len(ADMISSION_POLL_SECS) - 1)], remaining)
        self.polls += 1
        self.clock.sleep_until(self.clock.now() + delay)
        if self.cancel:
            self.cancel.check("waiting for a slot")


CANCEL_FILE = "tlx-cloud-cancel"


class Cancel:
    """The cancel flag of a run: set by SIGINT/SIGTERM/SIGHUP, or by
    `cloud_verify.py --cancel` in the same worktree (a file in its git
    directory, newer than the run's start: a run started in the background
    may not see a signal). Checked after the preflights, while waiting for a
    slot and immediately before the provider launch call; a cancel there
    launches nothing."""

    def __init__(self, path=None, started=None):
        self._path = path
        self.started = time.time() if started is None else started
        self.reason = None

    @property
    def path(self):
        # (Resolved when first needed: --list/--grant never look.)
        if self._path is None:
            self._path = os.path.join(git("rev-parse", "--absolute-git-dir"), CANCEL_FILE)
        return self._path

    def set(self, reason):
        self.reason = self.reason or reason

    def requested(self):
        if self.reason:
            return self.reason
        try:
            if os.stat(self.path).st_mtime >= self.started:
                return f"cancel requested ({self.path})"
        except OSError:
            pass
        return None

    def check(self, where):
        why = self.requested()
        if why:
            raise Cancelled(f"cancelled before {where} ({why}); nothing launched")

    @staticmethod
    def request(path=None):
        path = path or os.path.join(git("rev-parse", "--absolute-git-dir"), CANCEL_FILE)
        with open(path, "w") as f:
            f.write(f"{time.time()}\n")
        return path


def wait_for_quota(provider, offer, arch, minutes, ledger, owner, *, monotonic=None, sleep=None):
    """Probe only the refused offer; neither capacity refusals nor probes spend launches.

    The clock and sleep are injectable (`RetryClock`), so a test drives the whole
    wait without real time."""
    clock = RetryClock(monotonic, sleep)
    until = clock.now() + minutes * 60
    backoff = 120
    while True:
        remaining = until - clock.now()
        if remaining <= 0:
            raise CloudStop(f"quota wait expired for {offer.itype} in {offer.region}", 20)
        delay = min(backoff, remaining)
        log(f"quota wait: {offer.region} {offer.itype}; dry-run in {delay / 60:g} min")
        # Keep signal handling and heartbeat output responsive during long waits.
        clock.sleep_until(clock.now() + delay)
        try:
            lines = provider.describe_plan(offer, arch)
            for line in lines:
                log("quota dry-run: " + line)
            if not any("DryRun: would succeed" in line for line in lines):
                raise CloudStop("quota dry-run cannot prove capacity (network/key prerequisites unavailable)", 23)
            log(f"quota available: {offer.region} {offer.itype}; launching this offer once")
            return
        except CloudStop as error:
            if error.code != 20:
                raise
            log(f"quota dry-run refused: {offer.region} {offer.itype}: {error}")
            with ledger.locked() as rows:
                rows.append({"owner": owner, "time": time.time(), "region": offer.region, "type": offer.itype,
                             "status": "refused", "code": 20, "probe": True})
                ledger.write(rows)
        backoff = min(backoff * 2, 480)


def spot_quota_refusal(error):
    """A provider's spot quota refusal (of the dry-run admission or of the
    launch call): Tencent's LimitExceeded.UserSpotQuota / LimitExceeded.SpotQuota."""
    return error.code == 20 and (isinstance(error, ProviderQuotaFull) or "SpotQuota" in str(error))


def arm_checkpoint(provider, entry, cancel):
    """The last check before the provider's launch call: a cancel raises
    `Cancelled` (nothing launched); otherwise the reservation is marked as
    having reached the provider. Providers that do not call `checkpoint`
    themselves pass it here, before `launch` (conservatively: their setup
    calls count as the launch call)."""
    def checkpoint():
        if cancel is not None:
            cancel.check("the provider launch call")
        entry["api_called"] = True
    provider.checkpoint = checkpoint
    if not getattr(provider, "calls_checkpoint", False):
        checkpoint()


def launch_with_quota_wait(provider, machine, ips, fresh, a, ledger, owner, launched_ids, admitter=None, cancel=None,
                           *, wait_fn=None):
    """Admit, reserve and launch `machine.offer` once. A local admission
    refusal waits for a slot within the --wait-quota budget (read-only
    listings); a provider spot-quota refusal waits with same-offer dry-runs
    (`wait_for_quota`) and retries once. Returns the ledger entry. `wait_fn`
    lets the CLI wrapper keep its own patchable `wait_for_quota` binding."""
    wait = wait_for_quota if wait_fn is None else wait_fn
    retried = False
    while True:
        if cancel is not None:
            cancel.check("admission")
        view = admitter.view_fn() if admitter else None
        entry = {}
        try:
            with ledger.launch(owner, a, machine.offer,
                               admit=(lambda rows: admitter.decide(view, rows)) if admitter else None) as entry:
                machine.ledger_time = entry["time"]
                arm_checkpoint(provider, entry, cancel)
                try:
                    provider.launch(machine, ips, fresh, a.max_minutes, a.arch)
                except SkipOffer:
                    entry["status"] = "refused"
                    raise
                finally:
                    entry["instance"] = provider.find_launched(machine) if entry.get("api_called") else None
                    if entry["instance"]:
                        launched_ids.add(entry["instance"])
            return entry
        except AdmissionRefused as refusal:
            admitter.wait(refusal)
        except SkipOffer as error:
            if retried:
                raise CloudStop(f"same-offer launch retry refused after quota wait: {error}", 23) from error
            raise
        except CloudStop as error:
            if (retried or not a.wait_quota or not spot_quota_refusal(error)
                    or (entry.get("api_called") and provider.find_launched(machine))):
                raise
            if admitter and admitter.last:
                warning(f"the provider refused a launch the local count admitted ({admitter.last.line()}): it counts "
                        "more, or another limit applies (the ledger row records both views)")
            wait(provider, machine.offer, a.arch,
                 admitter.budget_minutes() if admitter else a.wait_quota, ledger, owner)
            retried = True


def instance_machine(provider, region, iid):
    """A Machine-shaped handle for an instance this invocation did not launch
    (termination and the leftover line only use its region and id)."""
    m = Machine(provider, Offer(0.0, region, "", ""))
    m.id = iid
    return m


def manage_instances(provider, a, owner, summary=None, released=None):
    """--list / --cleanup. `summary()` prints the account's slot use (every
    owner, so a worker can plan around the shared quota); `released(iids)`
    records terminated instances in the ledger."""
    if a.cleanup and not (a.mine or a.all):
        raise CloudStop("cleanup without --mine requires explicit --all", 25)
    left = retry_network(lambda: provider.leftovers(provider.all_regions, owner=owner if a.mine else None),
                         "list tagged instances")
    for region, iid, state in left:
        log(f"  {region}: {iid} {state}")
    log(f"{len(left)} tagged instance(s)" + (f" owned by {owner}" if a.mine else ""))
    if summary is not None and not a.cleanup:
        try:
            summary()
        except Exception as e:  # noqa: BLE001 - information only; the exit status is the listing's
            warning(f"cannot count the account's slots: {type(e).__name__}: {e}")
    active = [r for r in left if r[2].lower() not in TERMINAL_STATES]
    if a.cleanup:
        failed, gone = [], []
        for region, iid, _ in active:
            m = instance_machine(provider, region, iid)
            if not terminate_until_gone(provider, m):
                failed.append(iid)
                log(f"STOP: could not terminate {iid} in {region}: {provider.terminate_hint(m)}")
            else:
                gone.append(iid)
        if released is not None and gone:
            released(gone)
        return INFRA_FAIL if failed else 0
    return 1 if (active if a.mine else left) else 0


def prune_security_groups(provider, ledger, regions, *, coordinator_hub=False, authorize=None):
    """The only destructive SG operation: coordinator, idle account, launch lock.

    LaunchLedger.launch holds this same lock through the provider launch call,
    so zero-instance admission and deletion cannot race a supported launch.
    The check is account-wide even when pruning just one requested region.
    `authorize` lets the CLI wrapper pass its patchable `check_coordinator`."""
    (check_coordinator if authorize is None else authorize)(coordinator_hub)
    with ledger.locked() as rows:
        recent = [r for r in rows if r.get("provider") == provider.name
                  and r.get("status") in LAUNCH_STATUSES
                  and time.time() - r.get("time", 0) < IN_FLIGHT_SECS]
        if recent:
            raise CloudStop("security-group prune refused: recent launch reservations may not be visible yet; "
                            "wait for launch visibility and release", 25)
        left = provider.leftovers(provider.all_regions)
        if left:
            raise CloudStop(f"security-group prune refused: {len(left)} tagged instance(s) still exist "
                            "in the account; wait until all runs have released their instances", 25)
        provider.prune_ssh_rules(regions)
    return 0


