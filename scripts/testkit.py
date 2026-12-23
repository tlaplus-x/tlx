"""Shared helpers for the harness's Python test suite (``scripts/test_*.py``).

They make two classes of silent failure impossible to miss (2026-10-08, a
step-back review of the harness's test infrastructure):

* :class:`FakeClock` and :func:`with_fake_time` replace real time in a bounded
  retry loop with an injected, advancing clock, so a test drives minutes of
  backoff in microseconds instead of sleeping for real (one test once backed
  off for about ten minutes and had to be killed).
* :class:`NoPatchLeak` fails a test that leaves a ``unittest.mock`` patcher
  started. A bare ``patch(...).start()`` without a matching ``.stop()`` or
  ``addCleanup`` leaks process-wide and silently changes every later test (it
  broke ``test_merge_gate``'s progress tests once). ``GuardedTestCase`` is that
  mixin on top of ``unittest.TestCase``; harness tests should use it.
"""
import inspect
import os
from pathlib import Path
import re
import sys
import unittest
from unittest import mock


# ``_active_patches`` is a module-level list every patcher appends to on
# ``start()`` and removes from on ``stop()``; its length is the leak signal.
_ACTIVE_PATCHES = mock._patch._active_patches


def split_workflow_jobs(text: str) -> dict[str, str]:
    """Slice a GitHub Actions workflow into per-job text blocks under ``jobs:``."""
    match = re.search(r"^jobs:\n", text, re.M)
    if not match:
        raise AssertionError("workflow has no jobs: section")
    body = text[match.end():]
    headers = list(re.finditer(r"^  ([A-Za-z0-9_-]+):\n", body, re.M))
    jobs = {}
    for index, header in enumerate(headers):
        end = headers[index + 1].start() if index + 1 < len(headers) else len(body)
        jobs[header.group(1)] = body[header.start():end]
    return jobs


class FakeClock:
    """A deterministic clock for tests.

    ``clock()`` reads the current monotonic time; ``clock.sleep(secs)`` is a
    drop-in ``sleep`` that advances the clock instead of waiting, and records
    every slice in ``clock.sleeps`` so a test can assert the backoff schedule.
    ``clock.time`` is the wall-clock alias some call sites use.
    """

    def __init__(self, start=0.0):
        self.now = float(start)
        self.sleeps = []

    def __call__(self):
        return self.now

    def advance(self, seconds):
        self.now += float(seconds)
        return self.now

    def sleep(self, seconds):
        self.sleeps.append(float(seconds))
        self.now += float(seconds)
        return self.now

    # The wall clock many drivers read as ``time.time``; tests treat it as the
    # same monotonic instant, which is enough for a bounded loop's arithmetic.
    time = None  # set below, after the class body can reference the method


FakeClock.time = FakeClock.__call__


class StepClock:
    """A monotonic clock that advances by ``step`` on every reading."""

    def __init__(self, step=100.0):
        self.t, self.step = 0.0, step

    def __call__(self):
        self.t += self.step
        return self.t


def with_fake_time(fn, *args, clock=None, **kwargs):
    """Call ``fn`` with an injected clock wherever it accepts one.

    ``fn``'s ``sleep`` parameter (if any) becomes ``clock.sleep`` and its
    ``monotonic``/``now`` parameter becomes ``clock`` itself, so a loop that
    backs off runs to completion without real waiting. The clock is returned
    alongside the result so a test can assert the schedule:
    ``result, clock = with_fake_time(loop, ...)``.
    """
    clock = FakeClock() if clock is None else clock
    parameters = inspect.signature(fn).parameters
    for name, value in (("sleep", clock.sleep), ("monotonic", clock), ("now", clock)):
        if name in parameters and name not in kwargs:
            kwargs[name] = value
    return fn(*args, **kwargs), clock


def patch_depth():
    """How many ``unittest.mock`` patchers are started right now."""
    return len(_ACTIVE_PATCHES)


def _patch_name(patcher):
    target = getattr(patcher, "attribute", None)
    return str(target) if target else repr(patcher)


class NoPatchLeak:
    """Mixin: fail a test that leaves a ``unittest.mock`` patcher started.

    Compose it *before* ``unittest.TestCase`` (``class T(NoPatchLeak,
    unittest.TestCase)``) or use :class:`GuardedTestCase`. The check runs as an
    ``addCleanup`` registered last, so it runs after ``tearDown`` and any
    cleanup that stops a patcher; it reports the leak as a failure of the test
    that caused it, naming the leaked target, and stops the leaked patchers so
    they cannot poison later tests too. A patch started before the test (a
    module-level ``setUpModule`` patch) is the baseline and never flagged.
    """

    def run(self, result=None):
        self.addCleanup(self._assert_no_patch_leak, patch_depth())
        return super().run(result)

    def _assert_no_patch_leak(self, before):
        leaked = _ACTIVE_PATCHES[before:]
        if not leaked:
            return
        del _ACTIVE_PATCHES[before:]
        for patcher in leaked:
            try:
                patcher.stop()
            except Exception:  # noqa: BLE001 - the leak is the failure, not the stop
                pass
        raise AssertionError(
            f"test left {len(leaked)} mock patcher(s) started; every .start() needs a "
            "matching .stop() or addCleanup(patcher.stop): " + ", ".join(_patch_name(p) for p in leaked))


class GuardedTestCase(NoPatchLeak, unittest.TestCase):
    """The shared base class for the harness's Python tests."""


class AccessProvider:
    """Provider double for the operator-IP allowlist and SshAccess tests."""

    name, ssh_user, ssh_ports = "tencent", "ubuntu", [22, 443, 2222]

    def __init__(self, state="running", ips=("203.0.113.10",), write_error=None):
        self.state, self.ips, self.write_error = state, list(ips), write_error
        self.states, self.reads, self.writes, self.hints = [], 0, [], []

    def instance_state(self, m):
        self.states.append(m.id)
        self.reads += 1
        return self.state

    def public_ips(self, proxy):
        return list(self.ips)

    def allow_ssh(self, m, ips):
        self.writes.append(list(ips))
        if self.write_error:
            raise self.write_error
        return f"security group sg-1: ssh allowed from {', '.join(ips)} (3 new rule(s))"

    def allow_hint(self, m, ips):
        self.hints.append(list(ips))
        return f"tccli vpc CreateSecurityGroupPolicies --SecurityGroupId sg-1 --SecurityGroupPolicies {','.join(ips)}"


def write_recording_command(path, log_path, body="", *, record_entry=None):
    """Write an executable Python command double at `path` (HARNESS-22).

    Every invocation appends one JSON line recording its complete `sys.argv`
    (including `argv[0]`) to `log_path` before running `body`. `record_entry`
    is optional Python source for a dict merged into the recorded line, so a
    fixture can add observed state next to `argv`.
    """
    entry = "{'argv': sys.argv, **(%s)}" % record_entry if record_entry else "sys.argv"
    script = ("#!" + sys.executable + "\n"
              "import json, os, pathlib, sys\n"
              f"os.makedirs(os.path.dirname(os.path.abspath({str(log_path)!r})), exist_ok=True)\n"
              f"with open({str(log_path)!r}, 'a', encoding='utf-8') as _recording_log:\n"
              f"    _recording_log.write(json.dumps({entry}) + '\\n')\n"
              + body)
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(script, encoding='utf-8')
    os.chmod(path, 0o755)
    return path
