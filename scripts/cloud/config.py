"""Provider-neutral cloud configuration, stop-code policy and shared records.

This is a leaf module of ``scripts/cloud``: it owns the cloud config file
schema (identity and optional limits), ownership tags, offer ranking and price
history helpers, stop-code classification, and the public log/warning output
policy.  No other cloud module is imported here, so every other cloud module
may depend on it without creating an import cycle.
"""
import contextlib
import contextvars
import dataclasses
import datetime
import hashlib
import json
import os
import re
import time

from tlxlib import git

KEY_FILE = os.path.expanduser("~/.ssh/tlx-verify")
INFRA_FAIL = 3

# What the tests read from third_party/ (no Java remotely: tla2tools.jar is not needed).
# external/: the fetched external corpora (scripts/fetch-external.py) of the
# corpus-ext* suites.
THIRD_PARTY_FILTER = [
    "--exclude=.git/", "--exclude=*.jar", "--exclude=*_TTrace_*",
    "--include=/Examples/***", "--include=/community/***", "--include=/apalache/***",
    "--include=/tlapm/", "--include=/tlapm/library/***", "--include=/external/***", "--exclude=*",
]

# Bench and oracle mode (cloud_verify.py --bench, --oracle) also run TLC:
# tla2tools.jar and the community modules jar (scripts/tlc.py's class path)
# are uploaded too.
BENCH_THIRD_PARTY_FILTER = ["--include=/tla2tools.jar", "--include=/community/modules.jar"] + THIRD_PARTY_FILTER

# Oracle mode: the TLC result files of scripts/corpus.py that come back.
ORACLE_FILES = "tlc*.json"

TRIPLES = {"arm64": "aarch64-unknown-linux-gnu", "x86_64": "x86_64-unknown-linux-gnu"}

# Mirrors for China mainland (static.rust-lang.org and crates.io are slow or
# flaky from there).
RSPROXY = {
    "rustup_init": "https://rsproxy.cn/rustup-init.sh",
    "dist": "https://rsproxy.cn",
    "update_root": "https://rsproxy.cn/rustup",
    "index": "sparse+https://rsproxy.cn/index/",
}

# Ordered China mainland rustup mirrors tried before falling back to upstream
# (sh.rustup.rs). Tencent's own mirror is fast inside Tencent Cloud mainland
# VPCs; USTC and rsproxy.cn provide independent backups when one mirror stalls.
RUST_MIRRORS = (
    {
        "rustup_init": "https://mirrors.cloud.tencent.com/rustup/rustup/rustup-init.sh",
        "dist": "https://mirrors.cloud.tencent.com/rustup",
        "update_root": "https://mirrors.cloud.tencent.com/rustup/rustup",
    },
    {
        "rustup_init": "https://mirrors.ustc.edu.cn/rust-static/rustup/rustup-init.sh",
        "dist": "https://mirrors.ustc.edu.cn/rust-static",
        "update_root": "https://mirrors.ustc.edu.cn/rust-static/rustup",
    },
    {
        "rustup_init": RSPROXY["rustup_init"],
        "dist": RSPROXY["dist"],
        "update_root": RSPROXY["update_root"],
    },
)

# Environment variables that point subprocesses at a proxy.
PROXY_VARS = ("https_proxy", "HTTPS_PROXY", "http_proxy", "HTTP_PROXY", "all_proxy", "ALL_PROXY", "no_proxy", "NO_PROXY")

TERMINAL_STATES = {"terminated", "terminating", "shutdown", "deleted"}


class Interrupted(BaseException):
    pass


def stop_code(message):
    """Stable stop classes; capacity fallback remains an advisory."""
    msg = message.lower()
    if "quota" in msg or "limitexceeded" in msg:
        return 20
    if any(word in msg for word in ("risk", "frozen", "blacklist", "qualification", "arrear", "insufficientbalance", "notenoughbalance")):
        return 21
    if any(word in msg for word in ("forbidden", "forbid", "unauthorized", "accessdenied", "permission", "camnoauth")):
        return 22
    if any(word in msg for word in ("account mismatch", "authfailure", "invalidaccesskey", "signature", "credentials")):
        return 24
    if "budget" in msg:
        return 25
    if any(word in msg for word in ("launch", "refused", "no spot offers")):
        return 23
    return INFRA_FAIL


class CloudStop(Exception):
    def __init__(self, message, code=None):
        self.message = message
        self.code = code if code is not None else stop_code(message)
        super().__init__("STOP: " + message)


class InfraError(CloudStop):
    pass


def mask_identity(text):
    """`text` with every account or user number (a run of 6 or more digits)
    replaced by `***` and its last 3 digits: identity lines and account
    errors end up in transcripts and logs (2026-10-08: `--list` printed the
    whole account and uin), while the suffix and the user type still tell
    two identities apart."""
    return re.sub(r"\d{6,}", lambda m: "***" + m.group()[-3:], str(text))


class AccountError(CloudStop):
    """The credentials are missing, invalid or belong to the wrong identity.
    The message is masked (`mask_identity`): it names the configured and the
    actual identity."""

    def __init__(self, message):
        super().__init__(mask_identity(message), 24)


class ProviderQuotaFull(InfraError):
    """The provider's dry run of the exact launch request reported a quota
    limit: refused before the real launch call (stop code 20)."""

    def __init__(self, message):
        super().__init__(message, 20)


class SkipOffer(Exception):
    """The launch was refused for this offer; `scope` says what to skip: 'zone' or 'region'."""

    def __init__(self, scope, msg):
        super().__init__(msg)
        self.scope = scope


class AdmissionRefused(CloudStop):
    """The local admission refused a launch before any provider call."""

    def __init__(self, admission):
        super().__init__(admission.reason, admission.code)
        self.admission = admission


class Cancelled(Interrupted):
    """A cancel (signal or `--cancel`) seen at a checkpoint before the provider launch call."""


def owner_tag(branch):
    """A portable, bounded tag value; preserve valid branch names verbatim."""
    safe = re.sub(r"[^A-Za-z0-9_./-]", "_", branch)
    if safe != branch or len(safe) > 64:
        safe = safe[:51] + "-" + hashlib.sha256(branch.encode()).hexdigest()[:12]
    return safe


def current_owner(required=True):
    branch = git("symbolic-ref", "--quiet", "--short", "HEAD", check=False)
    if not branch and not required:
        return None
    if not branch:
        raise CloudStop("cloud ownership needs a current git branch", 25)
    return owner_tag(branch)


def warning(msg):
    print(f"WARNING (not a stop condition): {msg}", flush=True)


def log(msg):
    if msg.startswith(("WARNING (not a stop condition):", "STOP:")):
        print(msg, flush=True)
        return
    print(f"[cloud {time.strftime('%H:%M:%S')}] {msg}", flush=True)


# The expected cloud identities live outside the repository, in a local JSON
# file (CONFIG_PATH, or $TLX_CLOUD_CONFIG; see docs/cloud-verification.md). A
# provider refuses to run without its entry: check_account compares the CLI's
# caller identity with this entry and never accepts whatever the CLI reports.
CONFIG_ENV = "TLX_CLOUD_CONFIG"
CONFIG_PATH = "~/.config/tlx/cloud.json"
# provider: (required fields, an example entry with placeholder values)
CONFIG_FIELDS = {
    "aws": (("account", "profile"), {"account": "123456789012", "profile": "tlx"}),
    "aliyun": (("arn", "profile"), {"arn": "acs:ram::1234567890123456:user/tlx", "profile": "tlx"}),
    "tencent": (("arn", "profile", "selfterm_role"),
                {"arn": "qcs::cam:100000000001:uin/100000000002", "profile": "tlx", "selfterm_role": "tlx-verify-selfterm"}),
}


def config_path():
    return os.path.expanduser(os.environ.get(CONFIG_ENV) or CONFIG_PATH)


def cloud_identity(provider):
    """The configured identity of `provider`: a dict of CONFIG_FIELDS[provider]
    (non-empty strings). Exits with instructions when it is missing."""
    fields, example = CONFIG_FIELDS[provider]
    path = config_path()
    how = (f"Create {path} (or point ${CONFIG_ENV} at another file) with an entry like\n"
           f"  {{\"{provider}\": {json.dumps(example)}}}\n"
           f"holding the identity the {provider} CLI profile must have (docs/cloud-verification.md).")
    try:
        with open(path, encoding="utf-8") as f:
            cfg = json.load(f)
    except FileNotFoundError:
        raise AccountError(f"cloud_verify: no cloud config {path}; refusing to run.\n{how}") from None
    except (OSError, ValueError) as e:
        raise AccountError(f"cloud_verify: cannot read cloud config {path} ({e}); refusing to run.\n{how}") from None
    entry = cfg.get(provider) if isinstance(cfg, dict) else None
    if not isinstance(entry, dict):
        raise AccountError(f"cloud_verify: {path} has no {provider!r} entry; refusing to run.\n{how}")
    missing = [k for k in fields if not isinstance(entry.get(k), str) or not entry[k]]
    if missing:
        raise AccountError(f"cloud_verify: the {provider!r} entry of {path} lacks {', '.join(missing)}; refusing to run.\n{how}")
    return {k: entry[k] for k in fields}


# Optional per-provider limits in the same entry: the account's spot instance
# quota (the provider's own limit, e.g. Tencent's LimitExceeded.UserSpotQuota)
# and the number of concurrent instances an owner may run without a grant
# that says more (cloud_verify.py --grant OWNER --slots N).
LIMIT_FIELDS = {"spot_instance_quota": None, "default_share": 1}


def cloud_limits(provider):
    """{"spot_instance_quota": int or None, "default_share": int} of
    `provider` from the cloud config (defaults for absent fields or a missing
    file: the identity check refuses that case separately). A present field
    that is not a positive integer refuses the run."""
    try:
        with open(config_path(), encoding="utf-8") as f:
            cfg = json.load(f)
    except (OSError, ValueError):
        cfg = {}
    entry = cfg.get(provider) if isinstance(cfg, dict) else None
    entry = entry if isinstance(entry, dict) else {}
    out = {}
    for key, default in LIMIT_FIELDS.items():
        value = entry.get(key, default)
        if value is not None and (isinstance(value, bool) or not isinstance(value, int) or value <= 0):
            raise AccountError(f"cloud_verify: {provider}.{key} in {config_path()} must be a positive integer, not {value!r}")
        out[key] = value
    return out


def no_proxy_env(base=None):
    """`base` (default os.environ) without proxy variables: a stable source address."""
    return {k: v for k, v in (base or os.environ).items() if k not in PROXY_VARS}


@dataclasses.dataclass
class Offer:
    price: float        # per hour, in the provider's currency
    region: str
    zone: str
    itype: str
    vcpus: int = 0
    deprioritized: bool = False   # e.g. the region's reported quota is too small: tried last
    market: str = "spot"          # or "on-demand" (pay-as-you-go: only with --on-demand, after every spot offer)


@dataclasses.dataclass
class SlotHolder:
    """One instance (or in-flight launch) that holds an account quota slot."""
    region: str
    id: str | None                # None: a launch reserved in the ledger whose instance is not known yet
    state: str                    # the provider's state, or "in flight"/"just launched" from the ledger
    owner: str | None             # the owner tag; "(untagged)" for an instance outside tlx's tags
    market: str = "spot"          # or "on-demand"
    deadline: float | None = None  # epoch seconds by which the dead-man's switch has ended it, if known
    source: str = "provider"      # or "ledger"


def rank_offers(offers):
    """Offers in launch order: spot before on-demand, deprioritized last,
    then cheapest, then fewest vCPUs (the same price for less is a smaller
    machine), then by name for a stable order."""
    return sorted(offers, key=lambda o: (o.market != "spot", o.deprioritized, o.price, o.vcpus, o.region, o.zone, o.itype))


def latest_prices(records, now=None):
    """{(zone, itype): price} from price-history records (dicts with zone,
    itype, price, time as an aware datetime): per zone and type, the newest
    record not in the future (or the oldest one if all are)."""
    now = now or datetime.datetime.now(datetime.timezone.utc)
    best = {}
    for r in records:
        key = (r["zone"], r["itype"])
        cur = best.get(key)
        if cur is None:
            best[key] = r
            continue
        past, cur_past = r["time"] <= now, cur["time"] <= now
        if past and (not cur_past or r["time"] > cur["time"]) or not past and not cur_past and r["time"] < cur["time"]:
            best[key] = r
    return {k: float(r["price"]) for k, r in best.items()}


def auto_release_time(now, minutes, minimum=30, margin=2):
    """The UTC release time `minutes` from `now` as yyyy-MM-ddTHH:mm:00Z,
    rounded up to a whole minute, at least `minimum` + `margin` minutes
    ahead (Aliyun rejects release times less than 30 minutes ahead; the
    margin covers the time until the API sees the request)."""
    now = now.astimezone(datetime.timezone.utc)
    t = now + datetime.timedelta(minutes=max(minutes, minimum + margin))
    if t.second or t.microsecond:
        t = t.replace(second=0, microsecond=0) + datetime.timedelta(minutes=1)
    return t.strftime("%Y-%m-%dT%H:%M:00Z")


def deadman_user_data(max_minutes, extra_ssh_ports=()):
    """User data (a shell script run as root at first boot): a shutdown
    `max_minutes` after boot, and an extra sshd on `extra_ssh_ports` (for
    networks that block outbound port 22)."""
    s = f"#!/bin/bash\n# dead-man's switch\nshutdown -h +{max_minutes}\n"
    if extra_ssh_ports:
        ports = " ".join(f"-p {p}" for p in extra_ssh_ports)
        # A transient unit, so that the end of the user-data run does not take it down.
        s += ("# a second sshd on other ports (the main one keeps port 22)\n"
              f"mkdir -p /run/sshd && systemd-run --unit=tlx-sshd-extra /usr/sbin/sshd -D {ports} -o PidFile=/run/sshd-extra.pid\n")
    return s


# ---- request deadline context shared by provider leaves ----------------

import time as _time


_current = contextvars.ContextVar('cloud_request_deadline', default=None)


def active():
    return _current.get() is not None


@contextlib.contextmanager
def bound(until, *, now=None):
    """Nested bounds may shorten an existing absolute monotonic deadline."""
    previous = _current.get()
    if previous is not None:
        until = min(until, previous[0])
    token = _current.set((until, _time.monotonic if now is None else now))
    try:
        yield
    finally:
        _current.reset(token)


def remaining(cap=120):
    """Positive seconds a request may spend; expired contexts start no I/O."""
    state = _current.get()
    if state is None:
        return cap
    left = state[0] - state[1]()
    if left <= 0:
        raise TimeoutError('cloud recovery request deadline expired')
    return min(cap, left)


class Client:
    """Rebuild an SDK client with the remaining request budget for each call."""
    def __init__(self, factory):
        self.factory = factory

    def __getattr__(self, method):
        def call(*args, **kwargs):
            client = self.factory(remaining())
            return getattr(client, method)(*args, **kwargs)
        return call


def sleep_provider(provider, seconds):
    """Sleep in a provider polling/termination loop via `provider.clock`.

    An active request deadline caps the wait and refuses an already expired
    context, so a recovery or cleanup path never sleeps past its reserve.
    """
    if active():
        seconds = min(seconds, remaining(seconds))
    if seconds <= 0:
        return
    clock = getattr(provider, "clock", None)
    (clock.sleep if clock is not None else _time.sleep)(seconds)
