#!/usr/bin/env python3
"""Retry GitHub Actions runs whose only failed jobs were runnerless cancellations.

GitHub's hosted macOS runner queue can cancel a queued job before a runner is
assigned. The policy is deliberately narrow: a run is eligible for a bounded
`rerun-failed-jobs` only when at least one non-aggregator job was cancelled
without acquiring a runner (`runner_id == 0`, no `runner_name`, or no steps),
no non-aggregator job had any other non-success outcome, the run has not
exhausted its attempt budget, and no newer run supersedes it in the same
concurrency group (the pull request number or branch ref).

This module is the single policy owner for that decision. It is stdlib-only so
the workflow can run it directly on the trusted default branch without building
the project or executing code from the triggering run.
"""
import argparse
import json
import os
import sys
import urllib.error
import urllib.request

API_ROOT = "https://api.github.com"

#: Summary gate jobs are excluded from upstream outcome classification. When a
#: test job is runnerless-cancelled, the aggregator runs normally on Linux and
#: fails solely because a required upstream result was `cancelled`; that failure
#: must not disqualify the run from the retry it is meant to trigger.
AGGREGATOR_JOB_NAMES = frozenset({"CI", "Sanitizers"})

#: Conclusions that do not block a retry.
BENIGN_CONCLUSIONS = frozenset({"success", "skipped", "neutral"})

#: Workflow run events whose concurrency group is keyed by pull request number.
PULL_REQUEST_EVENTS = frozenset({"pull_request", "pull_request_target"})


def is_runnerless_cancelled(job):
    """Return whether a non-aggregator job was cancelled before runner assignment."""
    if job.get("name") in AGGREGATOR_JOB_NAMES:
        return False
    if job.get("conclusion") != "cancelled":
        return False
    return (
        not job.get("runner_id")
        or not job.get("runner_name")
        or len(job.get("steps") or []) == 0
    )


def _current_attempt_jobs(jobs, run_attempt):
    """Keep jobs belonging to `run_attempt`, tolerating absent attempt metadata."""
    if run_attempt is None:
        return list(jobs)
    return [job for job in jobs if job.get("run_attempt", run_attempt) == run_attempt]


def decide_rerun(jobs, *, run_attempt, max_attempts=3):
    """Decide whether a run qualifies for `rerun-failed-jobs`."""
    if run_attempt >= max_attempts:
        return False
    current = _current_attempt_jobs(jobs, run_attempt)
    runnerless_cancelled = []
    blocking_non_retryable = []
    for job in current:
        if job.get("name") in AGGREGATOR_JOB_NAMES:
            continue
        if is_runnerless_cancelled(job):
            runnerless_cancelled.append(job)
        elif job.get("conclusion") not in BENIGN_CONCLUSIONS:
            blocking_non_retryable.append(job)
    return bool(runnerless_cancelled) and not blocking_non_retryable


def _pull_request_numbers(run):
    numbers = set()
    for pull in run.get("pull_requests") or []:
        if isinstance(pull, dict) and pull.get("number") is not None:
            numbers.add(pull["number"])
    return numbers


def _head_repository_id(run):
    repository = run.get("head_repository")
    if isinstance(repository, dict):
        return repository.get("id")
    return None


def _same_concurrency_group(current, other):
    """Match runs in the same workflow concurrency group.

    Pull-request runs stay distinct from push refs even when GitHub omits their
    `pull_requests` metadata (as it does for fork PR runs): same PR numbers match
    directly, and without a PR number the fork's head repository ID plus branch
    identifies the head branch. Push and other non-PR runs match by branch ref.
    """
    current_is_pr = current.get("event") in PULL_REQUEST_EVENTS
    other_is_pr = other.get("event") in PULL_REQUEST_EVENTS
    if current_is_pr != other_is_pr:
        return False
    if not current_is_pr:
        branch = current.get("head_branch")
        return bool(branch) and branch == other.get("head_branch")
    current_numbers = _pull_request_numbers(current)
    other_numbers = _pull_request_numbers(other)
    if current_numbers and other_numbers:
        return bool(current_numbers & other_numbers)
    current_repo = _head_repository_id(current)
    other_repo = _head_repository_id(other)
    current_branch = current.get("head_branch")
    other_branch = other.get("head_branch")
    return (
        current_repo is not None
        and current_repo == other_repo
        and bool(current_branch)
        and current_branch == other_branch
    )


def _run_is_newer(candidate, current):
    candidate_created = candidate.get("created_at")
    current_created = current.get("created_at")
    if candidate_created and current_created and candidate_created != current_created:
        return candidate_created > current_created
    candidate_id = candidate.get("id")
    current_id = current.get("id")
    if isinstance(candidate_id, int) and isinstance(current_id, int):
        return candidate_id > current_id
    return False


def is_superseded(current_run, other_runs):
    """Return whether a newer run exists in the current run's concurrency group."""
    current_id = current_run.get("id")
    for other in other_runs:
        if other.get("id") == current_id:
            continue
        if not _same_concurrency_group(current_run, other):
            continue
        if _run_is_newer(other, current_run):
            return True
    return False


def _request(url, *, method="GET", token="", body=None):
    headers = {
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    data = None
    if body is not None:
        data = json.dumps(body).encode("utf-8")
        headers["Content-Type"] = "application/json"
    return urllib.request.Request(url, data=data, headers=headers, method=method)


def _response_status(response):
    status = getattr(response, "status", None)
    if isinstance(status, int):
        return status
    status = getattr(response, "code", None)
    if isinstance(status, int):
        return status
    getcode = getattr(response, "getcode", None)
    if callable(getcode):
        code = getcode()
        if isinstance(code, int):
            return code
    return None


def _next_link(header):
    """Extract the `rel="next"` URL from a GitHub `Link` response header."""
    if not header:
        return None
    for part in header.split(","):
        sections = part.split(";")
        if not sections:
            continue
        target = sections[0].strip()
        if not (target.startswith("<") and target.endswith(">")):
            continue
        if any(section.strip() in ('rel="next"', "rel=next") for section in sections[1:]):
            return target[1:-1]
    return None


def _get_json(url, *, token="", opener=None):
    response = (opener or urllib.request.urlopen)(_request(url, token=token))
    try:
        status = _response_status(response)
        if status is not None and status != 200:
            raise urllib.error.HTTPError(
                url,
                status,
                f"unexpected HTTP status {status}",
                getattr(response, "headers", None),
                None,
            )
        payload = json.loads(response.read().decode("utf-8"))
        headers = getattr(response, "headers", None)
    finally:
        close = getattr(response, "close", None)
        if callable(close):
            close()
    return payload, headers


def _link_header(headers):
    if headers is None:
        return None
    return headers.get("Link") or headers.get("link")


def fetch_run_jobs(repo, run_id, *, run_attempt=None, token="", opener=None):
    """Fetch all jobs for a run attempt, following `Link` pagination."""
    base_url = f"{API_ROOT}/repos/{repo}/actions/runs/{run_id}/jobs?per_page=100"
    url = base_url
    jobs = []
    page = 1
    while True:
        payload, headers = _get_json(url, token=token, opener=opener)
        raw_jobs = payload.get("jobs", []) if isinstance(payload, dict) else []
        jobs.extend(_current_attempt_jobs(raw_jobs, run_attempt))
        link = _link_header(headers)
        next_url = _next_link(link)
        if next_url:
            url = next_url
            page += 1
            continue
        # GitHub includes Link headers; retain a safe fallback for a full page
        # from a transport or mock that omits them.
        if link is None and len(raw_jobs) >= 100 and page < 1000:
            page += 1
            url = f"{base_url}&page={page}"
            continue
        break
    return jobs


def fetch_run(repo, run_id, *, token="", opener=None):
    """Fetch metadata for one workflow run."""
    url = f"{API_ROOT}/repos/{repo}/actions/runs/{run_id}"
    payload, _ = _get_json(url, token=token, opener=opener)
    if not isinstance(payload, dict):
        raise ValueError("workflow run response is not a JSON object")
    return payload


def fetch_workflow_runs(repo, workflow_id, *, token="", opener=None, stop_at_run_id=None):
    """Fetch workflow runs newest-first, stopping after `stop_at_run_id`."""
    base_url = f"{API_ROOT}/repos/{repo}/actions/workflows/{workflow_id}/runs?per_page=100"
    url = base_url
    runs = []
    page = 1
    while True:
        payload, headers = _get_json(url, token=token, opener=opener)
        raw_runs = payload.get("workflow_runs", []) if isinstance(payload, dict) else []
        runs.extend(raw_runs)
        if stop_at_run_id is not None and any(
            str(run.get("id")) == str(stop_at_run_id) for run in raw_runs
        ):
            break
        link = _link_header(headers)
        next_url = _next_link(link)
        if next_url:
            url = next_url
            page += 1
            continue
        if link is None and len(raw_runs) >= 100 and page < 1000:
            page += 1
            url = f"{base_url}&page={page}"
            continue
        break
    return runs


def trigger_rerun_failed_jobs(repo, run_id, token, *, opener=None):
    """POST `rerun-failed-jobs`, returning the HTTP status for the caller."""
    url = f"{API_ROOT}/repos/{repo}/actions/runs/{run_id}/rerun-failed-jobs"
    open_url = opener or urllib.request.urlopen
    try:
        response = open_url(_request(url, method="POST", token=token))
    except urllib.error.HTTPError as exc:
        return exc.code
    try:
        status = _response_status(response)
    finally:
        close = getattr(response, "close", None)
        if callable(close):
            close()
    return status if status is not None else 201


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, help="Repository in owner/name form")
    parser.add_argument("--run-id", required=True, help="Workflow run ID")
    parser.add_argument("--run-attempt", required=True, type=int, help="Current run attempt")
    parser.add_argument(
        "--max-attempts",
        type=int,
        default=3,
        help="Maximum attempt number before refusing to rerun (default: 3)",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Report whether a rerun would be requested without sending it",
    )
    args = parser.parse_args(argv)
    token = os.environ.get("GITHUB_TOKEN", "")

    try:
        jobs = fetch_run_jobs(
            args.repo,
            args.run_id,
            run_attempt=args.run_attempt,
            token=token,
        )
    except (urllib.error.HTTPError, urllib.error.URLError, OSError, ValueError) as exc:
        print(f"ci_retry: failed to fetch jobs: {exc}", file=sys.stderr)
        return 1

    if not decide_rerun(
        jobs,
        run_attempt=args.run_attempt,
        max_attempts=args.max_attempts,
    ):
        print("ci_retry: run does not qualify for a retry")
        return 0

    try:
        current_run = fetch_run(args.repo, args.run_id, token=token)
        workflow_id = current_run.get("workflow_id")
        if workflow_id is None:
            raise ValueError("workflow run metadata has no workflow_id")
        runs = fetch_workflow_runs(
            args.repo,
            workflow_id,
            token=token,
            stop_at_run_id=current_run.get("id"),
        )
    except (urllib.error.HTTPError, urllib.error.URLError, OSError, ValueError) as exc:
        print(f"ci_retry: failed to inspect superseding runs: {exc}", file=sys.stderr)
        return 1

    if is_superseded(current_run, runs):
        print("ci_retry: run is superseded by a newer run for the same PR or ref; not retrying")
        return 0
    if args.dry_run:
        print("ci_retry: dry run; would rerun failed jobs")
        return 0

    try:
        status = trigger_rerun_failed_jobs(args.repo, args.run_id, token)
    except (urllib.error.HTTPError, urllib.error.URLError, OSError) as exc:
        print(f"ci_retry: rerun request failed: {exc}", file=sys.stderr)
        return 1
    if status == 201:
        print("ci_retry: requested rerun of failed jobs")
        return 0
    if status == 409:
        print("ci_retry: rerun already requested or run superseded (HTTP 409); no action")
        return 0
    print(f"ci_retry: unexpected rerun response status {status}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
