"""CLI JSON transport, bounded retries and the launched machine transport.

Provider CLI capture lives here with the retry clock, network-error bounds,
the SSH/rsync machine handle, IPv4 public-address probing and termination
retries.  Every cloud module imports this leaf without cycles through
``cloud.config``.
"""
import http.client
import json
import os
import re
import shlex
import socket
import ssl
import subprocess
import sys
import time
import urllib.request

from tlxlib import fmt_secs
from cloud.config import (
    AccountError, InfraError, KEY_FILE, TERMINAL_STATES,
    bound as deadline_bound, log, no_proxy_env, remaining as request_remaining, warning,
)

CLI_TIMEOUT = 120


def cli_env(credential_prefixes):
    """Prevent ambient proxies and credentials from overriding the named profile."""
    return {k: v for k, v in no_proxy_env().items() if not k.startswith(credential_prefixes)}


def capture_json(cmd, *, env, missing, error):
    """Capture and reap one owned CLI child; decode success, delegate provider errors.

    `error` builds the provider's exception from combined stdout/stderr. Empty
    success is an empty object; malformed success JSON retains JSONDecodeError.
    subprocess.run kills and waits for the child when its 120s deadline expires.
    """
    try:
        p = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=request_remaining(CLI_TIMEOUT))
    except FileNotFoundError as e:
        raise AccountError(missing) from e
    except subprocess.TimeoutExpired as e:
        raise InfraError(f"{' '.join(cmd[:3])} timed out") from e
    if p.returncode != 0:
        raise error(p.stdout + p.stderr)
    return json.loads(p.stdout) if p.stdout.strip() else {}


# A transient network failure (DNS, a refused connection, a timeout) must not
# discard a finished run's results or leave a billed instance behind: provider
# calls and the final result transfers retry with bounded backoff before they
# are reported (HARNESS-06, HARNESS-09). The total is capped, and a stop
# reserves time to terminate the instance before the dead-man's switch.
NETWORK_RETRY_SECS = 600        # setup/provider retry budget for one operation
RESULT_TRANSFER_RETRY_SECS = 3600  # final copies may outlast a local network outage
NETWORK_RETRY_INITIAL_SECS = 5  # first backoff
NETWORK_RETRY_CAP_SECS = 60     # backoff ceiling
TERMINATE_RESERVE_SECS = 120    # kept free before the dead-man's switch

# Types a provider SDK may raise directly, plus the text its errors carry when
# it wraps one (tccli reports "code:CliError message:Name resolution error ...").
NETWORK_ERROR_TYPES = (socket.gaierror, socket.timeout, TimeoutError, ConnectionError,
                       ConnectionResetError, ConnectionRefusedError, ConnectionAbortedError,
                       BrokenPipeError, ssl.SSLError)
NETWORK_ERROR_HINTS = ("name resolution", "name or service not known", "no such host",
                       "temporary failure in name resolution", "nodename nor servname",
                       "getaddrinfo", "gaierror", "connection refused", "connection reset",
                       "connection aborted", "failed to establish a new connection",
                       "max retries exceeded", "network is unreachable", "no route to host",
                       "connect timed out", "operation timed out", "read timed out",
                       "request timed out", "timed out", "remote end closed connection",
                       "broken pipe", "eof occurred", "connection error", "network error")


class TransientFailure(Exception):
    """An attempt that may be retried; it drives `retry_network` for a step
    whose failure is an exit status (rsync), not an exception."""


def is_network_error(exc):
    """True when `exc` looks like a transient network failure worth retrying."""
    if isinstance(exc, NETWORK_ERROR_TYPES):
        return True
    text = str(exc).lower()
    return any(hint in text for hint in NETWORK_ERROR_HINTS)


def network_deadline(dead_at, reserve=TERMINATE_RESERVE_SECS, budget=NETWORK_RETRY_SECS,
                     now=None, monotonic=None):
    """Monotonic instant past which retrying must stop: `budget` seconds from
    now, never past `dead_at - reserve`, so the instance can still be
    terminated before the dead-man's switch. The clock is looked up at call
    time, so a test can substitute it."""
    now = time.time if now is None else now
    monotonic = time.monotonic if monotonic is None else monotonic
    secs = budget
    if dead_at is not None:
        secs = min(secs, dead_at - reserve - now())
    return monotonic() + max(0.0, secs)


class RetryClock:
    """One bounded retry loop's clock and sleep, injectable from the outside.

    A loop that reads ``time.monotonic`` and calls ``time.sleep`` directly can
    only be tested by waiting for real: one harness test backed off about ten
    minutes before it was killed (2026-10-08 step-back). Every retry loop that
    waits between attempts takes one of these, built from its own injectable
    ``sleep``/``monotonic`` keyword arguments, so a test passes
    ``testkit.FakeClock`` and the loop runs to completion in microseconds while
    still recording the schedule it would have slept.
    """

    def __init__(self, monotonic=None, sleep=None):
        self._monotonic = time.monotonic if monotonic is None else monotonic
        self._sleep = time.sleep if sleep is None else sleep

    def now(self):
        return self._monotonic()

    def sleep(self, seconds):
        if seconds > 0:
            self._sleep(seconds)

    def sleep_until(self, wake, slice_secs=60.0):
        """Sleep until the `wake` instant in slices of at most `slice_secs`, so a
        long wait stays interruptible (signal handling, heartbeat output)."""
        while (left := wake - self.now()) > 0:
            self.sleep(min(slice_secs, left))


def retry_bounded(attempt, what, retry=None, tries=None, until=None, gap=0.0,
                  sleep=None, monotonic=None, clock=None, on_retry=None):
    """Call `attempt`, repeating while `retry(result)` holds, bounded by `tries`
    attempts and/or the `until` instant (a clock reading); returns the result of
    the last attempt. `attempt` returns the loop's result (the caller reads what
    it needs from it); an exception propagates to the caller. `gap` seconds are
    slept between attempts through `clock` (a :class:`RetryClock`, built from
    `sleep`/`monotonic` when not given), and `on_retry(attempt, result)` may
    report each repeat. One call at least unless `until` is already past."""
    clock = RetryClock(monotonic, sleep) if clock is None else clock
    if until is not None and clock.now() >= until:
        return None
    attempt_no = 0
    while True:
        attempt_no += 1
        result = attempt()
        if retry is None or not retry(result):
            return result
        if (tries is not None and attempt_no >= tries) or (until is not None and clock.now() >= until):
            return result
        if on_retry is not None:
            on_retry(attempt_no, result)
        clock.sleep(gap(attempt_no) if callable(gap) else gap)


def retry_network(fn, what, deadline=None, budget=None, retry=None,
                  sleep=None, monotonic=None):
    """Run a network operation with bounded exponential backoff, then raise
    InfraError: a transient failure is retried for at most `budget` seconds
    (`NETWORK_RETRY_SECS` by default) and never past `deadline`. A non-network
    failure, and an interrupt (a BaseException, e.g. `Interrupted`), propagate
    unchanged. The clock is looked up at call time, so a test can substitute it."""
    retry = is_network_error if retry is None else retry
    sleep = time.sleep if sleep is None else sleep
    monotonic = time.monotonic if monotonic is None else monotonic
    budget = NETWORK_RETRY_SECS if budget is None else budget
    start, delay, attempt = monotonic(), NETWORK_RETRY_INITIAL_SECS, 0
    until = start + budget if deadline is None else min(start + budget, deadline)
    while True:
        if monotonic() >= until:
            raise InfraError(f"{what}: retry deadline expired before attempt {attempt + 1}")
        attempt += 1
        try:
            return fn()
        except Exception as e:  # noqa: BLE001 - only transient failures are retried
            if not retry(e):
                raise
            elapsed = monotonic() - start
            left = budget - elapsed if deadline is None else min(budget - elapsed, deadline - monotonic())
            if left <= delay:
                raise InfraError(f"{what}: still failing after {attempt} attempts in {fmt_secs(elapsed)}: {e}") from e
            warning(f"{what}: transient network failure ({e}); retry {attempt} in {fmt_secs(delay)}")
            sleep(delay)
            delay = min(delay * 2, NETWORK_RETRY_CAP_SECS)


def required_rsync(m, cmd, name, deadline=None, sleep=None, monotonic=None):
    """The final, authoritative copy of a result back to this machine: retry a
    bounded, backed-off number of times within `deadline`, then raise InfraError
    (HARNESS-06), so a transfer that never completed cannot yield a success
    receipt. A periodic best-effort copy uses `copy_back(..., quiet=True)`."""
    state = []

    def attempt():
        p = m.run(cmd, check=False, capture_output=True, ssh_deadline=deadline)
        if p.returncode:
            state[:] = [p.returncode, ((p.stdout or b"") + (p.stderr or b"")).decode(errors="replace").strip()[-400:]
                        + (f"; {p.ssh_diagnosis}" if hasattr(p, "ssh_diagnosis") else "")]
            raise TransientFailure(f"rsync exit {p.returncode}")

    try:
        retry_network(attempt, name, deadline=deadline, budget=RESULT_TRANSFER_RETRY_SECS,
                      retry=lambda e: isinstance(e, TransientFailure),
                      sleep=sleep, monotonic=monotonic)
    except InfraError as e:
        raise InfraError(f"required transfer failed: {e}" + (f": {state[1]}" if len(state) > 1 and state[1] else "")) from e


def copy_back(m, cmd, name, quiet, deadline=None):
    """One result transfer: a periodic best-effort copy (`quiet`) that never
    raises, or a required receipt (`required_rsync`)."""
    if quiet:
        m.run(cmd, check=False, capture_output=True)
    else:
        required_rsync(m, cmd, name, deadline=deadline)


def over_ssh(cmd):
    """Whether `cmd` reaches the instance over ssh: ssh(1), rsync over ssh
    (`-e` carries the transport) or git over an ssh:// remote. Every other
    command of a run is local, and a matching word in its output means
    nothing."""
    head = os.path.basename(cmd[0]) if cmd else ""
    if head == "ssh":
        return True
    if head == "rsync":
        return "-e" in cmd
    if head == "git":
        return any(isinstance(a, str) and a.startswith("ssh://") for a in cmd)
    return False



class Machine:
    """A launched instance: identity, ssh endpoint, cost accounting."""

    def __init__(self, provider, offer, proxy=None):
        self.provider, self.offer, self.proxy = provider, offer, proxy
        self.id = None
        self.ip = None
        self.port = 22
        self.token = None
        self.t_launch = None
        self.t_end = None
        self.terminated = False
        # ssh, rsync and git over ssh only use a proxy when told to
        # (ProxyCommand): keep proxy variables away from them.
        self.env = no_proxy_env()
        # The operator-IP allowlist's recovery hook (`cloud.allowlist.SshAccess`,
        # a duck-typed `run(attempt, cmd, step=None)`), attached by cloud_verify once the
        # machine is launched; without it `run` is the plain subprocess call.
        self.access = None

    @property
    def region(self):
        return self.offer.region

    @property
    def user(self):
        return self.provider.ssh_user

    def ssh_cmd(self, *extra, port=None):
        return ["ssh", "-F", "/dev/null", "-i", KEY_FILE, "-o", "IdentitiesOnly=yes", "-o", "StrictHostKeyChecking=no",
                "-o", "UserKnownHostsFile=/dev/null", "-o", "LogLevel=ERROR", "-o", "ServerAliveInterval=15",
                "-o", "ServerAliveCountMax=8", "-o", "ConnectTimeout=10", "-p", str(port or self.port),
                *(["-o", f"ProxyCommand=nc -X connect -x {self.proxy} %h %p"] if self.proxy else []),
                *extra, f"{self.user}@{self.ip}"]

    def ssh_transport(self):
        return " ".join(shlex.quote(a) for a in self.ssh_cmd()[:-1])

    def run(self, cmd, ssh_step=None, ssh_deadline=None, **kw):
        """Run one command against the instance. Every transport of the run -
        the ssh calls, the rsync transfers, the git push - goes through here,
        so this one place can notice that a failure is the operator's egress
        address having moved out of the security group rather than a sick
        instance (cloud/allowlist.py) and repair it before the caller's retry
        budget is spent on it."""
        options = {"env": self.env, **kw}
        if self.access is None:
            return subprocess.run(cmd, **options)
        # Even a visible setup step must retain stderr for diagnosis. Previously
        # apt inherited it, raised 255, and cleanup raced a background repair.
        relay_stderr = over_ssh(cmd) and not options.get("capture_output") and "stderr" not in options
        if relay_stderr:
            options["stderr"] = subprocess.PIPE
        check = options.pop("check", False)

        def attempt(remaining):
            bounded = dict(options)
            if over_ssh(cmd):
                bounded["timeout"] = min(options.get("timeout") or remaining, remaining)
            try:
                p = subprocess.run(cmd, **bounded)
            except subprocess.TimeoutExpired as error:
                if not over_ssh(cmd):
                    raise
                stderr = error.stderr or b""
                if isinstance(stderr, bytes):
                    stderr = stderr.decode(errors="replace")
                stderr += "\nssh transport operation timed out (client deadline)"
                stdout = error.stdout
                if options.get("text"):
                    if isinstance(stdout, bytes):
                        stdout = stdout.decode(errors="replace")
                else:
                    stderr = stderr.encode()
                p = subprocess.CompletedProcess(cmd, 255, stdout, stderr)
            if relay_stderr and p.stderr:
                sys.stderr.write(p.stderr.decode(errors="replace") if isinstance(p.stderr, bytes) else p.stderr)
            return p

        p = self.access.run(attempt, cmd, step=ssh_step, deadline=ssh_deadline)
        if check:
            p.check_returncode()
        return p

    def ssh(self, script, check=True, capture=False, step=None, deadline=None):
        p = self.run(self.ssh_cmd() + [script], capture_output=capture, text=True, ssh_step=step, ssh_deadline=deadline)
        if check and p.returncode != 0:
            raise InfraError(f"remote command failed (exit {p.returncode}): {script[:200]}" + (f"\n{p.stderr}" if capture else "")
                             + (f"\n{p.ssh_diagnosis}" if hasattr(p, "ssh_diagnosis") else ""))
        return p

    def wait_ssh(self, timeout=300, *, sleep=None, monotonic=None):
        """Wait until ssh answers on one of the provider's ports; use that port.

        The clock and sleep are injectable (`RetryClock`) so a test drives the
        poll without waiting for real."""
        clock = RetryClock(monotonic, sleep)

        def probe():
            for port in self.provider.ssh_ports:
                p = self.run(self.ssh_cmd("-o", "ConnectTimeout=5", port=port) + ["echo $SSH_CLIENT"], capture_output=True, text=True)
                if p.returncode == 0:
                    self.port = port
                    log(f"ssh up on port {port}; the instance sees this machine as {p.stdout.split()[0] if p.stdout.split() else '?'}")
                    return port
            return None

        if retry_bounded(probe, "ssh", retry=lambda port: port is None, until=clock.now() + timeout,
                         gap=3, clock=clock) is None:
            raise InfraError(f"ssh did not come up (ports {', '.join(map(str, self.provider.ssh_ports))})")

    def remote(self, path):
        return f"{self.user}@{self.ip}:{path}"

    def wall(self):
        return ((self.t_end or time.time()) - self.t_launch) if self.t_launch else 0.0

    def cost(self):
        return self.wall() / 3600 * self.offer.price


def ensure_local_key():
    """Create ~/.ssh/tlx-verify if missing; True if it was created now."""
    if os.path.exists(KEY_FILE):
        return False
    os.makedirs(os.path.dirname(KEY_FILE), mode=0o700, exist_ok=True)
    subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-C", "tlx-verify", "-f", KEY_FILE], check=True)
    log(f"created ssh key {KEY_FILE}")
    return True


def ipv4_create_connection(address, timeout=socket._GLOBAL_DEFAULT_TIMEOUT, source_address=None, **_):
    """`socket.create_connection` restricted to IPv4 addresses.

    The security-group rule needs this machine's IPv4 address. On a machine whose direct route
    prefers IPv6, the echo services answer with an IPv6 address and the launch stopped with
    "cannot determine this machine's public IP" (2026-10-09, n-n15).
    """
    host, port = address
    error = None
    for family, kind, proto, _name, sockaddr in socket.getaddrinfo(host, port, socket.AF_INET, socket.SOCK_STREAM):
        sock = socket.socket(family, kind, proto)
        try:
            if timeout is not socket._GLOBAL_DEFAULT_TIMEOUT:
                sock.settimeout(timeout)
            if source_address:
                sock.bind(source_address)
            sock.connect(sockaddr)
            return sock
        except OSError as e:
            error = e
            sock.close()
    raise error or OSError(f"no IPv4 address for {host}")


class _IPv4HTTPSConnection(http.client.HTTPSConnection):
    _create_connection = staticmethod(ipv4_create_connection)


class _IPv4HTTPSHandler(urllib.request.HTTPSHandler):
    def https_open(self, req):
        return self.do_open(_IPv4HTTPSConnection, req, context=self._context)


IP_ECHO_URLS = ("https://myip.ipip.net", "https://ifconfig.me/ip", "https://api.ipify.org", "https://checkip.amazonaws.com")


def direct_public_ip():
    """This machine's IPv4 address as seen without any proxy, asked over IPv4."""
    direct = urllib.request.build_opener(urllib.request.ProxyHandler({}), _IPv4HTTPSHandler())
    for url in IP_ECHO_URLS:
        try:
            with direct.open(url, timeout=request_remaining(10)) as r:
                text = r.read().decode(errors="replace")
            if m := re.search(r"\b(\d{1,3}(?:\.\d{1,3}){3})\b", text):
                return m.group(1)
        except Exception:  # noqa: BLE001 - try the next service
            pass
    raise InfraError("cannot determine this machine's public IPv4 address (" + ", ".join(IP_ECHO_URLS) + " failed)")


# --- Setup, verification, results ------------------------------------------------



def active_launch_leftovers(instances, launched_ids):
    """Leaks from this invocation; another concurrent owned launch is valid."""
    return [row for row in instances if row[1] in launched_ids and row[2].lower() not in TERMINAL_STATES]


def terminate_until_gone(provider, m, deadline=None, sleep=None, monotonic=None):
    """Terminate instance `m`, retrying terminate until the provider no longer
    reports it, or `deadline` (monotonic) passes; a network failure is retried
    instead of raised. The provider's own polling loop runs under the same
    deadline. On timeout an explicit LEFTOVER line with the manual command is
    printed (HARNESS-09), so a local outage cannot silently leave a billed
    instance. Returns True when the instance is gone."""
    sleep = time.sleep if sleep is None else sleep
    monotonic = time.monotonic if monotonic is None else monotonic
    hint = provider.terminate_hint(m)
    if deadline is None:
        deadline = monotonic() + NETWORK_RETRY_SECS
    for _ in range(NETWORK_RETRY_SECS // 5):
        if monotonic() >= deadline:
            break
        try:
            with deadline_bound(deadline, now=monotonic):
                if provider.terminate(m):
                    return True
        except Exception as e:  # noqa: BLE001 - a transient failure is retried below
            if not is_network_error(e):
                raise
            warning(f"terminate {m.id}: {e}")
        if monotonic() >= deadline:
            break
        sleep(5)
    print(f"LEFTOVER INSTANCE {m.id} {m.region}: terminate with\n    {hint}\n", flush=True)
    return False
