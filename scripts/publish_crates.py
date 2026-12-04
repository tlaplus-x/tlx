#!/usr/bin/env python3
"""Publish workspace crates to crates.io in topological order with sparse-index idempotency.

Derives the publishable crate DAG directly from ``cargo metadata`` (HARNESS-01),
verifies every publishable package matches the requested release version, skips
crates already present in the sparse index, and waits for sparse-index
propagation after each ``cargo publish`` before advancing to dependents.

The CLI parser is built and ``parse_args`` runs before any filesystem,
subprocess, or network access so ``scripts/cli_contract.py`` can introspect the
command line safely (HARNESS-02).
"""

import argparse
import heapq
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request

#: Strict stable semantic version (X.Y.Z), with optional leading ``v``.
STABLE_VERSION_RE = re.compile(r'^v?(?P<version>[0-9]+\.[0-9]+\.[0-9]+)$')
#: Semantic version allowing a prerelease suffix, with optional leading ``v``.
PRERELEASE_VERSION_RE = re.compile(
    r'^v?(?P<version>[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.-]+)?)$'
)
#: Valid crates.io package name characters (ASCII letters, digits, ``-``, ``_``).
CRATE_NAME_RE = re.compile(r'^[A-Za-z0-9_-]+$')

#: Upper bounds for numeric duration flags (CODE-16).
MAX_INDEX_TIMEOUT_S = 86400.0
MAX_POLL_INTERVAL_S = 3600.0
HTTP_REQUEST_TIMEOUT_S = 30.0


def build_parser() -> argparse.ArgumentParser:
    """Build the command-line parser without touching files, processes, or network."""
    parser = argparse.ArgumentParser(
        description=(
            'Publish workspace crates in topological order with sparse-index '
            'idempotency and propagation checks.'
        ),
    )
    parser.add_argument(
        '--version',
        required=True,
        help='release version to publish, with or without a leading v (X.Y.Z)',
    )
    parser.add_argument(
        '--allow-prerelease',
        action='store_true',
        help='allow publishing a prerelease version (X.Y.Z-prerelease)',
    )
    parser.add_argument(
        '--manifest-path',
        default='Cargo.toml',
        help='path to the workspace Cargo.toml manifest',
    )
    parser.add_argument(
        '--index-url',
        default='https://index.crates.io',
        help='base URL of the Cargo sparse registry index',
    )
    parser.add_argument(
        '--cargo',
        default='cargo',
        help='cargo executable to invoke for metadata and publishing',
    )
    parser.add_argument(
        '--index-timeout',
        default='180',
        help='seconds to wait for each published crate to appear in the sparse index',
    )
    parser.add_argument(
        '--poll-interval',
        default='3.0',
        help='seconds between sparse-index polls while waiting for propagation',
    )
    parser.add_argument(
        '--dry-run',
        action='store_true',
        help=(
            'verify metadata, version match, topological order, and sparse-index '
            'state without requiring CARGO_REGISTRY_TOKEN or running cargo publish'
        ),
    )
    return parser


def normalize_version(value: str, *, allow_prerelease: bool = False) -> str:
    """Return the bare semantic version or raise ``ValueError``."""
    match = STABLE_VERSION_RE.match(value)
    if match is not None:
        return match.group('version')
    pre_match = PRERELEASE_VERSION_RE.match(value)
    if pre_match is not None:
        if allow_prerelease:
            return pre_match.group('version')
        raise ValueError(
            f'refusing prerelease --version {value!r} without --allow-prerelease'
        )
    raise ValueError(f'invalid --version {value!r} (expected X.Y.Z)')


def parse_positive_seconds(raw: str, *, flag: str, maximum: float) -> float:
    """Parse and bound a positive finite duration in seconds (CODE-16)."""
    try:
        value = float(raw)
    except ValueError as error:
        raise ValueError(f'invalid {flag} {raw!r}: expected a positive number') from error
    if not math.isfinite(value) or value <= 0.0:
        raise ValueError(f'invalid {flag} {raw!r}: must be finite and > 0')
    if value > maximum:
        raise ValueError(f'invalid {flag} {raw!r}: exceeds maximum {maximum:g}s')
    return value


def normalize_index_url(raw: str) -> str:
    """Validate and normalize the sparse index base URL."""
    url = raw.strip().rstrip('/')
    if not (url.startswith('http://') or url.startswith('https://')):
        raise ValueError(f'invalid --index-url {raw!r}: expected http:// or https:// URL')
    return url


def sparse_index_path(crate_name: str) -> str:
    """Return the Cargo sparse-index relative path for ``crate_name``."""
    if not crate_name or CRATE_NAME_RE.match(crate_name) is None:
        raise ValueError(f'invalid crate name {crate_name!r}')
    lower = crate_name.lower()
    length = len(lower)
    if length == 1:
        return f'1/{lower}'
    if length == 2:
        return f'2/{lower}'
    if length == 3:
        return f'3/{lower[0]}/{lower}'
    return f'{lower[:2]}/{lower[2:4]}/{lower}'


def load_workspace_metadata(cargo: str, manifest_path: str) -> dict:
    """Invoke ``cargo metadata --no-deps --locked`` and return the parsed JSON."""
    cmd = [
        cargo,
        'metadata',
        '--manifest-path',
        manifest_path,
        '--no-deps',
        '--locked',
        '--format-version',
        '1',
    ]
    try:
        done = subprocess.run(cmd, capture_output=True, text=True, check=False)
    except OSError as error:
        raise ValueError(f'failed to execute {cargo!r}: {error}') from error
    if done.returncode != 0:
        detail = done.stderr.strip() or done.stdout.strip() or f'exit status {done.returncode}'
        raise ValueError(f'cargo metadata failed: {detail}')
    try:
        data = json.loads(done.stdout)
    except json.JSONDecodeError as error:
        raise ValueError(f'cargo metadata returned invalid JSON: {error}') from error
    if not isinstance(data, dict) or not isinstance(data.get('packages'), list):
        raise ValueError('cargo metadata output missing packages list')
    return data


def resolve_publish_order(metadata: dict, expected_version: str) -> list[str]:
    """Validate publishable workspace crates and return deterministic topological order.

    Excludes packages with ``publish == []`` (i.e. ``publish = false``).
    Considers ``normal``, ``build``, and versioned ``dev`` dependencies
    (``req != "*"``) among publishable workspace packages, because Cargo
    requires versioned dev-dependencies to exist in the registry index at
    ``cargo publish`` time.
    """
    packages = metadata.get('packages', [])
    publishable: dict[str, dict] = {}
    for pkg in packages:
        if not isinstance(pkg, dict) or 'name' not in pkg or 'version' not in pkg:
            raise ValueError('malformed package entry in cargo metadata')
        if pkg.get('publish') == []:
            continue
        name = pkg['name']
        if name in publishable:
            raise ValueError(f'duplicate publishable workspace package {name!r}')
        publishable[name] = pkg

    if not publishable:
        raise ValueError('no publishable workspace packages found')

    mismatches = [
        f'{name} ({pkg["version"]} != {expected_version})'
        for name, pkg in sorted(publishable.items())
        if pkg['version'] != expected_version
    ]
    if mismatches:
        raise ValueError(
            'workspace package version mismatch: ' + ', '.join(mismatches)
        )

    dependents: dict[str, set[str]] = {name: set() for name in publishable}
    in_degree: dict[str, int] = {name: 0 for name in publishable}

    for name, pkg in publishable.items():
        seen_deps: set[str] = set()
        for dep in pkg.get('dependencies', []):
            dep_name = dep.get('name')
            if dep_name not in publishable:
                continue
            kind = dep.get('kind')
            if kind == 'dev' and dep.get('req', '*') == '*':
                continue
            if dep_name in seen_deps:
                continue
            seen_deps.add(dep_name)
            dependents[dep_name].add(name)
            in_degree[name] += 1

    ready = [name for name, deg in in_degree.items() if deg == 0]
    heapq.heapify(ready)
    order: list[str] = []

    while ready:
        current = heapq.heappop(ready)
        order.append(current)
        for child in dependents[current]:
            in_degree[child] -= 1
            if in_degree[child] == 0:
                heapq.heappush(ready, child)

    if len(order) != len(publishable):
        cyclic = sorted(name for name, deg in in_degree.items() if deg > 0)
        raise ValueError(
            'dependency cycle among publishable workspace crates: ' + ', '.join(cyclic)
        )

    return order


def index_has_version(
    index_url: str,
    crate_name: str,
    version: str,
    *,
    timeout: float = HTTP_REQUEST_TIMEOUT_S,
) -> bool:
    """Return True if ``crate_name@version`` is present in the Cargo sparse index.

    HTTP 404 means the crate is not yet in the index. Any other HTTP status,
    transport error, or malformed NDJSON line raises ``RuntimeError``.
    """
    url = f'{index_url}/{sparse_index_path(crate_name)}'
    request = urllib.request.Request(
        url,
        headers={
            'Cache-Control': 'no-cache',
            'Accept': 'text/plain',
            'User-Agent': 'tlx-publish-crates/1',
        },
    )
    try:
        with urllib.request.urlopen(request, timeout=timeout) as response:
            status = getattr(response, 'status', 200)
            if status != 200:
                raise RuntimeError(f'sparse index returned HTTP {status} for {url}')
            body = response.read().decode('utf-8')
    except urllib.error.HTTPError as error:
        if error.code == 404:
            return False
        raise RuntimeError(f'sparse index returned HTTP {error.code} for {url}') from error
    except (urllib.error.URLError, OSError, UnicodeDecodeError) as error:
        raise RuntimeError(f'sparse index query failed for {url}: {error}') from error

    expected_name = crate_name.lower()
    for line_no, raw_line in enumerate(body.splitlines(), start=1):
        line = raw_line.strip()
        if not line:
            continue
        try:
            entry = json.loads(line)
        except json.JSONDecodeError as error:
            raise RuntimeError(
                f'malformed JSON in sparse index {url} line {line_no}: {error}'
            ) from error
        if not isinstance(entry, dict) or not isinstance(entry.get('vers'), str):
            raise RuntimeError(
                f'malformed index entry in sparse index {url} line {line_no}'
            )
        entry_name = entry.get('name')
        if not isinstance(entry_name, str):
            raise RuntimeError(
                f'missing crate name in sparse index {url} line {line_no}'
            )
        if entry_name.lower() == expected_name and entry['vers'] == version:
            return True
    return False


def wait_for_index(
    index_url: str,
    crate_name: str,
    version: str,
    *,
    timeout: float,
    poll_interval: float,
) -> None:
    """Poll the sparse index until ``crate_name@version`` appears or timeout expires."""
    deadline = time.monotonic() + timeout
    while True:
        remaining = deadline - time.monotonic()
        req_timeout = min(HTTP_REQUEST_TIMEOUT_S, max(1.0, remaining))
        if index_has_version(index_url, crate_name, version, timeout=req_timeout):
            return
        remaining = deadline - time.monotonic()
        if remaining <= 0.0:
            raise RuntimeError(
                f'timed out after {timeout:g}s waiting for '
                f'{crate_name}@{version} to appear in {index_url}'
            )
        time.sleep(min(poll_interval, remaining))


def publish_crate(cargo: str, manifest_path: str, crate_name: str) -> None:
    """Run ``cargo publish`` for one workspace crate and verify exit code 0."""
    cmd = [
        cargo,
        'publish',
        '--manifest-path',
        manifest_path,
        '--locked',
        '--no-verify',
        '-p',
        crate_name,
    ]
    try:
        done = subprocess.run(cmd, check=False)
    except OSError as error:
        raise RuntimeError(f'failed to execute {cargo!r} for {crate_name}: {error}') from error
    if done.returncode != 0:
        raise RuntimeError(
            f'cargo publish failed for {crate_name} with exit code {done.returncode}'
        )


def main(argv=None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    prog = Path(__file__).name

    try:
        version = normalize_version(args.version, allow_prerelease=args.allow_prerelease)
        index_url = normalize_index_url(args.index_url)
        index_timeout = parse_positive_seconds(
            args.index_timeout, flag='--index-timeout', maximum=MAX_INDEX_TIMEOUT_S
        )
        poll_interval = parse_positive_seconds(
            args.poll_interval, flag='--poll-interval', maximum=MAX_POLL_INTERVAL_S
        )
        if not args.dry_run and not os.environ.get('CARGO_REGISTRY_TOKEN', '').strip():
            raise ValueError(
                'CARGO_REGISTRY_TOKEN must be set and non-empty unless --dry-run is specified'
            )
        metadata = load_workspace_metadata(args.cargo, args.manifest_path)
        order = resolve_publish_order(metadata, version)
    except ValueError as error:
        print(f'{prog}: error: {error}', file=sys.stderr)
        return 2

    print(f'publish plan ({len(order)} crates for v{version}): ' + ', '.join(order))

    try:
        for crate in order:
            if index_has_version(index_url, crate, version):
                print(f'skip {crate}@{version} (already in index)')
                continue
            if args.dry_run:
                print(f'dry-run {crate}@{version} (not yet in index)')
                continue
            print(f'publishing {crate}@{version}')
            publish_crate(args.cargo, args.manifest_path, crate)
            wait_for_index(
                index_url,
                crate,
                version,
                timeout=index_timeout,
                poll_interval=poll_interval,
            )
            print(f'verified {crate}@{version} in sparse index')
    except RuntimeError as error:
        print(f'{prog}: error: {error}', file=sys.stderr)
        return 1

    return 0


if __name__ == '__main__':
    raise SystemExit(main())
