"""Required provider surface, shared by CLI providers and the AWS SDK adapter.

Architecture is explicit in discovery, planning and launch. `owner=None` lists
all project-tagged leftovers; a supplied owner must filter at the provider.
Provider-specific quota, role, billing and risk policies are not transport policy.
`instance_state`, `allow_ssh` and `allow_hint` serve the operator-IP allowlist a
running instance's ssh depends on (cloud/allowlist.py): whether the instance is
still there, an add-only widening of this project's own ssh group for this
machine's current public address, and the exact provider call that would do it.
Optional hooks (reap, check_deadman, slot_holders, checkpoint) are capability
checked by the caller and deliberately excluded from this required surface.
`SessionState` is the session surface the remote phases read; `Hooks` is the
entrypoint callback record passed into a session. Both live here so
`cloud/session.py` and `cloud/remote.py` share them without importing each other.
"""
import dataclasses
from typing import Any, Callable, Protocol, TYPE_CHECKING, runtime_checkable

from cloud.config import InfraError, sleep_provider

if TYPE_CHECKING:
    from cloud.config import Offer


@runtime_checkable
class Provider(Protocol):
    name: str
    currency: str
    ssh_user: str
    home: str
    ssh_ports: list[int]
    default_regions: list[str]
    all_regions: list[str]
    label_suffix: str
    default_ssh_proxy: str
    min_lifetime_minutes: int

    def check_account(self) -> str: ...
    def default_types(self, arch: str, tier: str = "quick") -> list[str]: ...
    def offers(self, types: list[str], arch: str, regions: list[str]) -> list["Offer"]: ...
    def mainland(self, region: str) -> bool: ...
    def describe_plan(self, offer: "Offer", arch: str) -> list[str]: ...
    def launch(self, m: Any, ips: list[str], fresh_key: bool, max_minutes: int, arch: str) -> None: ...
    def find_launched(self, m: Any) -> str | None: ...
    def instance_state(self, m: Any) -> str | None: ...
    def allow_ssh(self, m: Any, ips: list[str]) -> str: ...
    def allow_hint(self, m: Any, ips: list[str]) -> str: ...
    def wait_ready(self, m: Any) -> None: ...
    def terminate(self, m: Any) -> bool: ...
    def terminate_hint(self, m: Any) -> str: ...
    def leftovers(self, regions: list[str], owner: str | None = None) -> list[tuple[str, str, str]]: ...
    def packages_script(self) -> str: ...
    def java_script(self) -> str: ...
    def public_ips(self, proxy: str) -> list[str]: ...


@dataclasses.dataclass(frozen=True)
class Hooks:
    """The entrypoint functions the phases call back into.

    `launch` reserves and launches one offer (the ledger admission checkpoint
    lives with it) and `key` ensures this machine's ssh key exists. Both are
    read when the session is built rather than bound at import, so a unit test
    that patches the live target -- `cloud.admission.launch_with_quota_wait`
    or `cloud.transport.ensure_local_key` -- keeps patching what the boot phase
    calls.
    """
    launch: Callable
    key: Callable


class SessionState(Protocol):
    """The mutable run state `cloud/remote.py`'s phases read and update."""
    a: Any
    plan: Any
    cancel: Any
    hooks: Hooks
    phases: dict
    then_results: list
    machine: Any
    used_regions: set
    launched_ids: set
    rc: int
    fetched_at: float | None


def next_cidr(used, base="172.16"):
    """The first unused /24 under `base`.0.0/16 (deterministic order)."""
    return next(c for c in (f"{base}.{i}.0/24" for i in range(256)) if c not in used)


def identity_mismatch(label, profile, actual, expected):
    """The shared refusal text when a provider identity is not the configured one."""
    where = f"{label} " if label else ""
    return f"cloud_verify: {where}profile {profile!r} is {actual}, expected {expected}; aborting"


READY_ATTEMPTS = 100
READY_POLL_SECONDS = 3


def classify_instance_state(present, state, gone_states, stopped_states):
    """The shared instance_state vocabulary: gone, stopped or running."""
    if not present or state in gone_states:
        return "gone"
    return "stopped" if state in stopped_states else "running"


def wait_until_running(provider, m, observe, ready_states, bad_states, ready_label):
    """Poll a just-launched instance to ready on the provider's shared clock.

    `observe()` returns `(raw_state, public_ip)` or None while the instance is
    not visible yet. A ready state requires a public IP; a gone/stopped state
    fails immediately instead of burning the poll budget.
    """
    for _ in range(READY_ATTEMPTS):
        observed = observe()
        if observed is not None:
            state, ip = observed
            if state in ready_states:
                if not ip:
                    raise InfraError("the instance has no public IP")
                m.ip = ip
                return
            if state in bad_states:
                raise InfraError(f"{m.id} is {state}")
        sleep_provider(provider, READY_POLL_SECONDS)
    raise InfraError(f"{m.id} did not reach {ready_label}")
