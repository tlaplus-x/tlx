"""Unit tests for `scripts/ci_retry.py`: runnerless-cancel detection and bounded retries."""
import contextlib
import io
import json
import os
import sys
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))

import ci_retry


class FakeResponse:
    def __init__(self, payload, *, status=200, link=None):
        self._body = json.dumps(payload).encode("utf-8")
        self.status = status
        self.headers = {}
        if link is not None:
            self.headers["Link"] = link
        self.closed = False

    def read(self):
        return self._body

    def close(self):
        self.closed = True


class RecordingOpener:
    def __init__(self, responses):
        self.responses = list(responses)
        self.requests = []

    def __call__(self, request):
        self.requests.append(request)
        if not self.responses:
            raise AssertionError("unexpected HTTP request")
        item = self.responses.pop(0)
        if isinstance(item, BaseException):
            raise item
        return item


def job(name, conclusion, *, runner_id=1000001, runner_name="GitHub Actions 1", steps=None, run_attempt=None):
    data = {
        "name": name,
        "conclusion": conclusion,
        "runner_id": runner_id,
        "runner_name": runner_name,
        "steps": [{"name": "Set up job"}] if steps is None else steps,
    }
    if run_attempt is not None:
        data["run_attempt"] = run_attempt
    return data


RUNNERLESS_MACOS = {
    "name": "macOS tests and conformance (macos-15)",
    "conclusion": "cancelled",
    "runner_id": 0,
    "runner_name": "",
    "steps": [],
}

FAILED_GATE = {
    "name": "CI",
    "conclusion": "failure",
    "runner_id": 1000008727,
    "runner_name": "GitHub Actions 1000008727",
    "steps": [{"name": "Set up job"}],
}


def positive_jobs(run_attempt=1):
    return [
        job("Rust tests (ubuntu-24.04)", "success", run_attempt=run_attempt),
        job("Conformance (ubuntu-24.04)", "success", run_attempt=run_attempt),
        {**RUNNERLESS_MACOS, "run_attempt": run_attempt},
        {**FAILED_GATE, "run_attempt": run_attempt},
    ]


def workflow_run(
    run_id,
    *,
    created_at,
    event="push",
    head_branch="main",
    head_sha="a" * 40,
    workflow_id=99,
    pull_requests=None,
    head_repository_id=None,
):
    data = {
        "id": run_id,
        "workflow_id": workflow_id,
        "event": event,
        "head_branch": head_branch,
        "head_sha": head_sha,
        "created_at": created_at,
        "conclusion": "cancelled",
    }
    if pull_requests is not None:
        data["pull_requests"] = [{"number": number} for number in pull_requests]
    if head_repository_id is not None:
        data["head_repository"] = {"id": head_repository_id}
    return data


class RunnerlessCancellationDecisionTest(unittest.TestCase):
    def test_aggregator_names(self):
        self.assertEqual(ci_retry.AGGREGATOR_JOB_NAMES, frozenset({"CI", "Sanitizers"}))

    def test_runnerless_cancellation_requires_cancelled_and_no_runner_or_steps(self):
        positive = (
            RUNNERLESS_MACOS,
            {"name": "macOS tests and conformance (macos-15)", "conclusion": "cancelled",
             "runner_id": 0, "runner_name": "GitHub Actions 9", "steps": [{"name": "Set up job"}]},
            {"name": "macOS tests and conformance (macos-15)", "conclusion": "cancelled",
             "runner_id": 9, "runner_name": "", "steps": [{"name": "Set up job"}]},
            {"name": "macOS tests and conformance (macos-15)", "conclusion": "cancelled",
             "runner_id": 9, "runner_name": "GitHub Actions 9", "steps": []},
            {"name": "macOS tests and conformance (macos-15)", "conclusion": "cancelled",
             "runner_id": None, "runner_name": None, "steps": None},
            {"name": "macOS tests and conformance (macos-15)", "conclusion": "cancelled"},
        )
        for item in positive:
            with self.subTest(job=item):
                self.assertTrue(ci_retry.is_runnerless_cancelled(item))

        negative = (
            job("macOS tests and conformance (macos-15)", "failure", runner_id=0, runner_name="", steps=[]),
            job("macOS tests and conformance (macos-15)", "cancelled"),
            job("CI", "cancelled", runner_id=0, runner_name="", steps=[]),
            job("Sanitizers", "cancelled", runner_id=0, runner_name="", steps=[]),
            job("Rust tests (ubuntu-24.04)", "timed_out", runner_id=0, runner_name="", steps=[]),
        )
        for item in negative:
            with self.subTest(job=item):
                self.assertFalse(ci_retry.is_runnerless_cancelled(item))

    def test_positive_retry_below_attempt_cap_with_failed_aggregator(self):
        for attempt in (1, 2):
            with self.subTest(attempt=attempt):
                self.assertTrue(ci_retry.decide_rerun(positive_jobs(attempt), run_attempt=attempt))

    def test_refuses_at_attempt_cap(self):
        for attempt in (3, 4):
            with self.subTest(attempt=attempt):
                self.assertFalse(ci_retry.decide_rerun(positive_jobs(attempt), run_attempt=attempt))

    def test_max_attempts_changes_attempt_bound(self):
        self.assertTrue(ci_retry.decide_rerun(positive_jobs(3), run_attempt=3, max_attempts=4))
        self.assertFalse(ci_retry.decide_rerun(positive_jobs(2), run_attempt=2, max_attempts=2))

    def test_refuses_real_failure_alongside_runnerless_cancellation(self):
        jobs = positive_jobs(1) + [job("Rust tests (ubuntu-24.04)", "failure")]
        self.assertFalse(ci_retry.decide_rerun(jobs, run_attempt=1))

    def test_refuses_post_acquisition_cancellation(self):
        acquired_cancel = job(
            "Conformance (ubuntu-24.04)",
            "cancelled",
            runner_id=42,
            runner_name="GitHub Actions 10",
            steps=[{"name": "Set up job"}],
        )
        self.assertFalse(ci_retry.is_runnerless_cancelled(acquired_cancel))
        self.assertFalse(ci_retry.decide_rerun([acquired_cancel, FAILED_GATE], run_attempt=1))
        self.assertFalse(ci_retry.decide_rerun([RUNNERLESS_MACOS, acquired_cancel], run_attempt=1))

    def test_refuses_all_success(self):
        jobs = [job("Rust tests (ubuntu-24.04)", "success"), job("CI", "success")]
        self.assertFalse(ci_retry.decide_rerun(jobs, run_attempt=1))

    def test_refuses_other_blocking_outcomes(self):
        for conclusion in ("failure", "timed_out", "action_required", "startup_failure", "cancelled"):
            with self.subTest(conclusion=conclusion):
                job_blocking = job(
                    "Rust tests (ubuntu-24.04)",
                    conclusion,
                    runner_id=42,
                    runner_name="GitHub Actions 10",
                    steps=[{"name": "Set up job"}],
                )
                self.assertFalse(ci_retry.decide_rerun([RUNNERLESS_MACOS, job_blocking], run_attempt=1))

    def test_ignores_other_attempt_jobs(self):
        old_failure = job("Rust tests (ubuntu-24.04)", "failure", run_attempt=1)
        current = positive_jobs(2)
        self.assertTrue(ci_retry.decide_rerun([old_failure, *current], run_attempt=2))
        self.assertFalse(ci_retry.decide_rerun([old_failure], run_attempt=2))


class SupersededDecisionTest(unittest.TestCase):
    def test_older_pr_run_is_superseded_only_by_newer_same_pr(self):
        current = workflow_run(
            100,
            created_at="2026-01-01T10:00:00Z",
            event="pull_request",
            head_branch="feature",
            pull_requests=[7],
        )
        older_same_pr = workflow_run(
            50,
            created_at="2026-01-01T09:59:00Z",
            event="pull_request",
            head_branch="feature",
            pull_requests=[7],
        )
        newer_same_pr = workflow_run(
            200,
            created_at="2026-01-01T10:01:00Z",
            event="pull_request",
            head_branch="feature-renamed",
            pull_requests=[7],
        )
        newer_other_pr = workflow_run(
            300,
            created_at="2026-01-01T10:02:00Z",
            event="pull_request",
            head_branch="feature",
            pull_requests=[8],
        )
        self.assertTrue(ci_retry.is_superseded(current, [current, newer_same_pr, older_same_pr]))
        self.assertFalse(ci_retry.is_superseded(current, [current, newer_other_pr, older_same_pr]))

    def test_older_main_run_is_superseded_only_by_newer_same_ref(self):
        current = workflow_run(100, created_at="2026-01-01T10:00:00Z", head_branch="main")
        older_main = workflow_run(50, created_at="2026-01-01T09:59:00Z", head_branch="main")
        newer_main = workflow_run(200, created_at="2026-01-01T10:01:00Z", head_branch="main")
        newer_branch = workflow_run(300, created_at="2026-01-01T10:02:00Z", head_branch="release")
        self.assertTrue(ci_retry.is_superseded(current, [current, newer_main, older_main]))
        self.assertFalse(ci_retry.is_superseded(current, [current, newer_branch, older_main]))

    def test_current_run_is_not_superseded_by_older_run(self):
        current = workflow_run(200, created_at="2026-01-01T10:01:00Z", head_branch="main")
        older = workflow_run(100, created_at="2026-01-01T10:00:00Z", head_branch="main")
        self.assertFalse(ci_retry.is_superseded(current, [current, older]))

    def test_fork_pr_run_without_pull_request_metadata_uses_head_repo_and_branch(self):
        current = workflow_run(
            100,
            created_at="2026-01-01T10:00:00Z",
            event="pull_request",
            head_branch="main",
            pull_requests=[],
            head_repository_id=111,
        )
        older_same_fork = workflow_run(
            90,
            created_at="2026-01-01T09:59:00Z",
            event="pull_request",
            head_branch="main",
            pull_requests=[],
            head_repository_id=111,
        )
        newer_same_fork = workflow_run(
            200,
            created_at="2026-01-01T10:01:00Z",
            event="pull_request",
            head_branch="main",
            pull_requests=[],
            head_repository_id=111,
        )
        newer_upstream_push = workflow_run(
            300,
            created_at="2026-01-01T10:02:00Z",
            event="push",
            head_branch="main",
        )
        newer_other_fork = workflow_run(
            400,
            created_at="2026-01-01T10:03:00Z",
            event="pull_request",
            head_branch="main",
            pull_requests=[],
            head_repository_id=222,
        )
        self.assertTrue(ci_retry.is_superseded(current, [current, newer_same_fork, older_same_fork]))
        self.assertFalse(ci_retry.is_superseded(current, [current, newer_upstream_push, older_same_fork]))
        self.assertFalse(ci_retry.is_superseded(current, [current, newer_other_fork, older_same_fork]))


class GitHubTransportTest(unittest.TestCase):
    def test_fetch_run_jobs_follows_pagination_and_filters_attempt(self):
        next_url = "https://api.github.com/repos/acme/tlx/actions/runs/42/jobs?per_page=100&page=2"
        link = f'<{next_url}>; rel="next", <{next_url}>; rel="last"'
        old_failure = job("Rust tests (ubuntu-24.04)", "failure", run_attempt=1)
        page1 = FakeResponse(
            {
                "total_count": 4,
                "jobs": [{**RUNNERLESS_MACOS, "run_attempt": 2}, old_failure],
            },
            link=link,
        )
        page2 = FakeResponse(
            {
                "total_count": 4,
                "jobs": [
                    {**FAILED_GATE, "run_attempt": 2},
                    job("Quality and Python tests", "success", run_attempt=2),
                ],
            }
        )
        opener = RecordingOpener([page1, page2])
        jobs = ci_retry.fetch_run_jobs("acme/tlx", 42, run_attempt=2, token="secret", opener=opener)

        self.assertEqual(
            {item["name"] for item in jobs},
            {"macOS tests and conformance (macos-15)", "CI", "Quality and Python tests"},
        )
        self.assertEqual(len(opener.requests), 2)
        first, second = opener.requests
        self.assertEqual(first.get_method(), "GET")
        self.assertEqual(
            first.full_url,
            "https://api.github.com/repos/acme/tlx/actions/runs/42/jobs?per_page=100",
        )
        self.assertEqual(second.full_url, next_url)
        self.assertEqual(first.get_header("Authorization"), "Bearer secret")
        self.assertEqual(first.get_header("Accept"), "application/vnd.github+json")
        self.assertEqual(first.get_header("X-github-api-version"), "2022-11-28")
        self.assertTrue(page1.closed)
        self.assertTrue(page2.closed)
        self.assertTrue(ci_retry.decide_rerun(jobs, run_attempt=2))

    def test_fetch_run_jobs_paginates_full_page_without_link_header(self):
        page1_jobs = [job(f"Job {i}", "success") for i in range(100)]
        page2_jobs = [RUNNERLESS_MACOS]
        opener = RecordingOpener(
            [
                FakeResponse({"jobs": page1_jobs}),
                FakeResponse({"jobs": page2_jobs}),
            ]
        )
        jobs = ci_retry.fetch_run_jobs("acme/tlx", 7, run_attempt=1, opener=opener)
        self.assertEqual(len(jobs), 101)
        self.assertEqual(len(opener.requests), 2)
        self.assertTrue(opener.requests[1].full_url.endswith("?per_page=100&page=2"))

    def test_fetch_run_jobs_propagates_http_failure(self):
        error = urllib.error.HTTPError("https://api.github.com", 500, "server error", {}, None)
        opener = RecordingOpener([error])
        with self.assertRaises(urllib.error.HTTPError):
            ci_retry.fetch_run_jobs("acme/tlx", 42, run_attempt=1, opener=opener)

    def test_fetch_run_reads_metadata(self):
        metadata = workflow_run(42, created_at="2026-01-01T10:00:00Z")
        response = FakeResponse(metadata)
        opener = RecordingOpener([response])
        result = ci_retry.fetch_run("acme/tlx", 42, token="secret", opener=opener)
        self.assertEqual(result, metadata)
        self.assertEqual(
            opener.requests[0].full_url,
            "https://api.github.com/repos/acme/tlx/actions/runs/42",
        )
        self.assertEqual(opener.requests[0].get_header("Authorization"), "Bearer secret")
        self.assertTrue(response.closed)

    def test_fetch_workflow_runs_stops_after_current_run_page(self):
        current = workflow_run(42, created_at="2026-01-01T10:00:00Z")
        newer = workflow_run(43, created_at="2026-01-01T10:01:00Z")
        next_url = "https://api.github.com/repos/acme/tlx/actions/workflows/99/runs?per_page=100&page=2"
        response = FakeResponse(
            {"workflow_runs": [newer, current]},
            link=f'<{next_url}>; rel="next"',
        )
        opener = RecordingOpener([response])
        runs = ci_retry.fetch_workflow_runs(
            "acme/tlx",
            99,
            token="secret",
            opener=opener,
            stop_at_run_id=42,
        )
        self.assertEqual([run["id"] for run in runs], [43, 42])
        self.assertEqual(len(opener.requests), 1)
        self.assertEqual(
            opener.requests[0].full_url,
            "https://api.github.com/repos/acme/tlx/actions/workflows/99/runs?per_page=100",
        )
        self.assertTrue(ci_retry.is_superseded(current, runs))

    def test_fetch_workflow_runs_follows_pagination_to_current_run(self):
        next_url = "https://api.github.com/repos/acme/tlx/actions/workflows/99/runs?per_page=100&page=2"
        newer = workflow_run(43, created_at="2026-01-01T10:01:00Z")
        current = workflow_run(42, created_at="2026-01-01T10:00:00Z")
        opener = RecordingOpener(
            [
                FakeResponse({"workflow_runs": [newer]}, link=f'<{next_url}>; rel="next"'),
                FakeResponse({"workflow_runs": [current]}),
            ]
        )
        runs = ci_retry.fetch_workflow_runs(
            "acme/tlx",
            99,
            opener=opener,
            stop_at_run_id=42,
        )
        self.assertEqual([run["id"] for run in runs], [43, 42])
        self.assertEqual(len(opener.requests), 2)
        self.assertEqual(opener.requests[1].full_url, next_url)

    def test_trigger_rerun_posts_expected_request_and_returns_201(self):
        opener = RecordingOpener([FakeResponse({}, status=201)])
        status = ci_retry.trigger_rerun_failed_jobs("acme/tlx", 42, "secret", opener=opener)
        self.assertEqual(status, 201)
        self.assertEqual(len(opener.requests), 1)
        request = opener.requests[0]
        self.assertEqual(request.get_method(), "POST")
        self.assertEqual(
            request.full_url,
            "https://api.github.com/repos/acme/tlx/actions/runs/42/rerun-failed-jobs",
        )
        self.assertEqual(request.get_header("Authorization"), "Bearer secret")
        self.assertEqual(request.get_header("Accept"), "application/vnd.github+json")
        self.assertEqual(request.get_header("X-github-api-version"), "2022-11-28")

    def test_trigger_rerun_returns_409_or_500_from_http_error(self):
        for code in (409, 500):
            with self.subTest(code=code):
                error = urllib.error.HTTPError("https://api.github.com", code, "error", {}, None)
                opener = RecordingOpener([error])
                self.assertEqual(
                    ci_retry.trigger_rerun_failed_jobs("acme/tlx", 42, "secret", opener=opener),
                    code,
                )


class MainTest(unittest.TestCase):
    def _run_main(self, argv, responses):
        opener = RecordingOpener(responses)
        env = {"GITHUB_TOKEN": "secret"}
        captured = io.StringIO()
        with mock.patch.object(ci_retry.urllib.request, "urlopen", side_effect=opener), \
                mock.patch.dict(os.environ, env, clear=False), \
                contextlib.redirect_stdout(captured), \
                contextlib.redirect_stderr(captured):
            rc = ci_retry.main(argv)
        return rc, opener.requests, captured.getvalue()

    def _ready_responses(self, *, attempt=1, current=None, runs=None, tail=()):
        if current is None:
            current = workflow_run(42, created_at="2026-01-01T10:00:00Z")
        if runs is None:
            runs = [current]
        return [
            FakeResponse({"jobs": positive_jobs(attempt)}),
            FakeResponse(current),
            FakeResponse({"workflow_runs": runs}),
            *tail,
        ]

    def test_main_requests_rerun_on_runnerless_cancellation(self):
        current = workflow_run(
            42,
            created_at="2026-01-01T10:05:00Z",
            event="pull_request",
            head_branch="feature",
            pull_requests=[7],
        )
        older = workflow_run(
            41,
            created_at="2026-01-01T10:00:00Z",
            event="pull_request",
            head_branch="feature",
            pull_requests=[7],
        )
        responses = self._ready_responses(
            current=current,
            runs=[current, older],
            tail=[FakeResponse({}, status=201)],
        )
        rc, requests, output = self._run_main(
            ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "1", "--max-attempts", "3"],
            responses,
        )
        self.assertEqual(rc, 0)
        self.assertEqual(len(requests), 4)
        self.assertEqual(requests[0].get_method(), "GET")
        self.assertTrue(requests[0].full_url.endswith("/repos/acme/tlx/actions/runs/42/jobs?per_page=100"))
        self.assertTrue(requests[1].full_url.endswith("/repos/acme/tlx/actions/runs/42"))
        self.assertTrue(requests[2].full_url.endswith("/repos/acme/tlx/actions/workflows/99/runs?per_page=100"))
        self.assertEqual(requests[3].get_method(), "POST")
        self.assertTrue(requests[3].full_url.endswith("/repos/acme/tlx/actions/runs/42/rerun-failed-jobs"))
        self.assertIn("requested rerun", output)

    def test_main_does_not_post_for_superseded_run(self):
        cases = (
            (
                "pull_request",
                workflow_run(
                    42,
                    created_at="2026-01-01T10:00:00Z",
                    event="pull_request",
                    head_branch="feature",
                    pull_requests=[7],
                ),
                workflow_run(
                    43,
                    created_at="2026-01-01T10:01:00Z",
                    event="pull_request",
                    head_branch="feature",
                    pull_requests=[7],
                ),
            ),
            (
                "main",
                workflow_run(42, created_at="2026-01-01T10:00:00Z", event="push", head_branch="main"),
                workflow_run(43, created_at="2026-01-01T10:01:00Z", event="push", head_branch="main"),
            ),
            (
                "fork_pull_request",
                workflow_run(
                    42,
                    created_at="2026-01-01T10:00:00Z",
                    event="pull_request",
                    head_branch="main",
                    pull_requests=[],
                    head_repository_id=111,
                ),
                workflow_run(
                    43,
                    created_at="2026-01-01T10:01:00Z",
                    event="pull_request",
                    head_branch="main",
                    pull_requests=[],
                    head_repository_id=111,
                ),
            ),
        )
        cancelled_gate_jobs = [
            job("Rust tests (ubuntu-24.04)", "success"),
            {**RUNNERLESS_MACOS},
            {**FAILED_GATE, "conclusion": "cancelled"},
        ]
        self.assertTrue(ci_retry.decide_rerun(cancelled_gate_jobs, run_attempt=1))
        for label, current, newer in cases:
            with self.subTest(case=label):
                responses = [
                    FakeResponse({"jobs": cancelled_gate_jobs}),
                    FakeResponse(current),
                    FakeResponse({"workflow_runs": [newer, current]}),
                ]
                rc, requests, output = self._run_main(
                    ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "1"],
                    responses,
                )
                self.assertEqual(rc, 0)
                self.assertEqual(len(requests), 3)
                self.assertTrue(all(request.get_method() == "GET" for request in requests))
                self.assertEqual(
                    sum("/rerun-failed-jobs" in request.full_url for request in requests),
                    0,
                )
                self.assertIn("superseded", output)

    def test_main_posts_for_fork_pr_when_newer_run_is_unrelated(self):
        current = workflow_run(
            42,
            created_at="2026-01-01T10:00:00Z",
            event="pull_request",
            head_branch="main",
            pull_requests=[],
            head_repository_id=111,
        )
        unrelated_cases = (
            (
                "upstream_push",
                workflow_run(
                    43,
                    created_at="2026-01-01T10:01:00Z",
                    event="push",
                    head_branch="main",
                ),
            ),
            (
                "other_fork",
                workflow_run(
                    44,
                    created_at="2026-01-01T10:02:00Z",
                    event="pull_request",
                    head_branch="main",
                    pull_requests=[],
                    head_repository_id=222,
                ),
            ),
        )
        for label, newer in unrelated_cases:
            with self.subTest(case=label):
                responses = [
                    FakeResponse({"jobs": positive_jobs(1)}),
                    FakeResponse(current),
                    FakeResponse({"workflow_runs": [newer, current]}),
                    FakeResponse({}, status=201),
                ]
                rc, requests, output = self._run_main(
                    ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "1"],
                    responses,
                )
                self.assertEqual(rc, 0)
                self.assertEqual(len(requests), 4)
                self.assertEqual(requests[3].get_method(), "POST")
                self.assertTrue(requests[3].full_url.endswith("/rerun-failed-jobs"))
                self.assertIn("requested rerun", output)

    def test_main_dry_run_fetches_but_does_not_post(self):
        rc, requests, output = self._run_main(
            ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "1", "--dry-run"],
            self._ready_responses(),
        )
        self.assertEqual(rc, 0)
        self.assertEqual(len(requests), 3)
        self.assertTrue(all(request.get_method() == "GET" for request in requests))
        self.assertIn("dry run", output)

    def test_main_run_attempt_and_max_attempts_control_decision(self):
        rc, requests, output = self._run_main(
            ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "2", "--max-attempts", "2"],
            [FakeResponse({"jobs": positive_jobs(2)})],
        )
        self.assertEqual(rc, 0)
        self.assertEqual(len(requests), 1)
        self.assertIn("does not qualify", output)

        rc, requests, output = self._run_main(
            ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "2", "--max-attempts", "3"],
            self._ready_responses(attempt=2, tail=[FakeResponse({}, status=201)]),
        )
        self.assertEqual(rc, 0)
        self.assertEqual(len(requests), 4)
        self.assertEqual(requests[3].get_method(), "POST")

    def test_main_treats_http_409_as_benign_noop(self):
        error = urllib.error.HTTPError("https://api.github.com", 409, "conflict", {}, None)
        rc, requests, output = self._run_main(
            ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "1"],
            self._ready_responses(tail=[error]),
        )
        self.assertEqual(rc, 0)
        self.assertEqual(len(requests), 4)
        self.assertIn("409", output)

    def test_main_fails_nonzero_on_unexpected_rerun_status_or_network_error(self):
        error = urllib.error.HTTPError("https://api.github.com", 500, "server error", {}, None)
        rc, requests, output = self._run_main(
            ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "1"],
            self._ready_responses(tail=[error]),
        )
        self.assertEqual(rc, 1)
        self.assertEqual(len(requests), 4)
        self.assertIn("500", output)

        network = urllib.error.URLError("offline")
        rc, requests, output = self._run_main(
            ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "1"],
            self._ready_responses(tail=[network]),
        )
        self.assertEqual(rc, 1)
        self.assertEqual(len(requests), 4)
        self.assertIn("offline", output)

    def test_main_fails_nonzero_when_supersession_inspection_fails(self):
        error = urllib.error.HTTPError("https://api.github.com", 500, "server error", {}, None)
        metadata = workflow_run(42, created_at="2026-01-01T10:00:00Z")
        cases = (
            ([FakeResponse({"jobs": positive_jobs(1)}), error], 2),
            (
                [
                    FakeResponse({"jobs": positive_jobs(1)}),
                    FakeResponse(metadata),
                    error,
                ],
                3,
            ),
            (
                [
                    FakeResponse({"jobs": positive_jobs(1)}),
                    FakeResponse({**metadata, "workflow_id": None}),
                ],
                2,
            ),
        )
        for responses, expected_requests in cases:
            with self.subTest(response_count=expected_requests):
                rc, requests, output = self._run_main(
                    ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "1"],
                    responses,
                )
                self.assertEqual(rc, 1)
                self.assertEqual(len(requests), expected_requests)
                self.assertTrue(all(request.get_method() == "GET" for request in requests))
                self.assertIn("failed to inspect superseding runs", output)

    def test_main_fails_nonzero_on_fetch_error(self):
        error = urllib.error.HTTPError("https://api.github.com", 500, "server error", {}, None)
        rc, requests, output = self._run_main(
            ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "1"],
            [error],
        )
        self.assertEqual(rc, 1)
        self.assertEqual(len(requests), 1)
        self.assertIn("failed to fetch jobs", output)

    def test_main_does_not_post_when_all_jobs_succeeded(self):
        jobs = [job("Rust tests (ubuntu-24.04)", "success"), job("CI", "success")]
        rc, requests, output = self._run_main(
            ["--repo", "acme/tlx", "--run-id", "42", "--run-attempt", "1"],
            [FakeResponse({"jobs": jobs})],
        )
        self.assertEqual(rc, 0)
        self.assertEqual(len(requests), 1)
        self.assertIn("does not qualify", output)


if __name__ == "__main__":
    unittest.main()
