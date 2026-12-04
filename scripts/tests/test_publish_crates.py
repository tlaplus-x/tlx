"""Tests for scripts/publish_crates.py topological ordering, idempotency, and refusals.

Uses a local ThreadingHTTPServer sparse-index mock and a faithful fake cargo
executable recording complete argv (including argv[0], HARNESS-22) inside
tempdirs.TemporaryDirectory (CODE-22).
"""

import http.server
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import threading
import tomllib
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import publish_crates
import tempdirs

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / 'scripts/publish_crates.py'


def current_workspace_version() -> str:
    manifest = tomllib.loads((ROOT / 'Cargo.toml').read_text(encoding='utf-8'))
    return manifest['workspace']['package']['version']


class SparseIndexState:
    """Thread-safe in-memory Cargo sparse index backing the local HTTP server."""

    def __init__(self, initial: dict[str, list[str]] | None = None):
        self._lock = threading.Lock()
        self.entries: dict[str, list[dict[str, str]]] = {}
        self.pending: dict[str, tuple[int, dict[str, str]]] = {}
        self.requests: list[str] = []
        self.forced_status: dict[str, int] = {}
        self.raw_bodies: dict[str, bytes] = {}
        for crate, versions in (initial or {}).items():
            path = '/' + publish_crates.sparse_index_path(crate)
            self.entries[path] = [{'name': crate, 'vers': v} for v in versions]

    def add_version(self, crate: str, version: str, *, delay_polls: int = 0) -> None:
        path = '/' + publish_crates.sparse_index_path(crate)
        record = {'name': crate, 'vers': version}
        with self._lock:
            if delay_polls > 0:
                self.pending[path] = (delay_polls, record)
            else:
                self.entries.setdefault(path, []).append(record)

    def handle_get(self, path: str) -> tuple[int, bytes]:
        with self._lock:
            self.requests.append(path)
            if path in self.forced_status:
                return self.forced_status[path], b'forced error\n'
            if path in self.raw_bodies:
                return 200, self.raw_bodies[path]
            if path in self.pending:
                remaining, record = self.pending[path]
                if remaining <= 1:
                    del self.pending[path]
                    self.entries.setdefault(path, []).append(record)
                else:
                    self.pending[path] = (remaining - 1, record)
            rows = self.entries.get(path)
            if not rows:
                return 404, b'not found\n'
            body = '\n'.join(json.dumps(row) for row in rows) + '\n'
            return 200, body.encode('utf-8')


class SparseIndexServer:
    """Context-managed local HTTP server serving a SparseIndexState."""

    def __init__(self, state: SparseIndexState):
        self.state = state

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(handler_self):  # noqa: N802
                status, body = state.handle_get(handler_self.path)
                handler_self.send_response(status)
                handler_self.send_header('Content-Type', 'text/plain; charset=utf-8')
                handler_self.send_header('Content-Length', str(len(body)))
                handler_self.end_headers()
                handler_self.wfile.write(body)

            def do_POST(handler_self):  # noqa: N802
                length = int(handler_self.headers.get('Content-Length', '0'))
                payload = json.loads(handler_self.rfile.read(length).decode('utf-8'))
                state.add_version(
                    payload['name'],
                    payload['vers'],
                    delay_polls=payload.get('delay_polls', 0),
                )
                handler_self.send_response(200)
                handler_self.end_headers()

            def log_message(handler_self, fmt, *args):
                pass

        self._server = http.server.ThreadingHTTPServer(('127.0.0.1', 0), Handler)
        self.url = f'http://127.0.0.1:{self._server.server_address[1]}'
        self._thread = threading.Thread(target=self._server.serve_forever, daemon=True)

    def start(self) -> 'SparseIndexServer':
        self._thread.start()
        return self

    def close(self) -> None:
        self._server.shutdown()
        self._server.server_close()
        self._thread.join(timeout=5)


def write_fake_cargo(
    directory: Path,
    *,
    log_path: Path,
    metadata: dict,
    index_url: str | None = None,
    publish_version: str = '0.2.1',
    delay_polls: int = 0,
    fail_crate: str | None = None,
    register_on_publish: bool = True,
) -> Path:
    """Create an executable fake cargo recording full argv (argv[0] included)."""
    meta_path = directory / 'metadata.json'
    meta_path.write_text(json.dumps(metadata), encoding='utf-8')
    script = directory / 'fake-cargo'
    config = {
        'log_path': str(log_path),
        'meta_path': str(meta_path),
        'index_url': index_url,
        'publish_version': publish_version,
        'delay_polls': delay_polls,
        'fail_crate': fail_crate,
        'register_on_publish': register_on_publish,
    }
    config_path = directory / 'fake-cargo-config.json'
    config_path.write_text(json.dumps(config), encoding='utf-8')

    script.write_text(
        f'#!{sys.executable}\n'
        'import json, sys, urllib.request\n'
        f'cfg = json.loads(open({str(config_path)!r}, encoding="utf-8").read())\n'
        'with open(cfg["log_path"], "a", encoding="utf-8") as fh:\n'
        '    fh.write(json.dumps(sys.argv) + "\\n")\n'
        'if len(sys.argv) >= 2 and sys.argv[1] == "metadata":\n'
        '    sys.stdout.write(open(cfg["meta_path"], encoding="utf-8").read())\n'
        '    raise SystemExit(0)\n'
        'if len(sys.argv) >= 2 and sys.argv[1] == "publish":\n'
        '    crate = sys.argv[sys.argv.index("-p") + 1]\n'
        '    if cfg["fail_crate"] == crate:\n'
        '        sys.stderr.write(f"simulated publish failure for {crate}\\n")\n'
        '        raise SystemExit(101)\n'
        '    if cfg["register_on_publish"] and cfg["index_url"]:\n'
        '        body = json.dumps({\n'
        '            "name": crate,\n'
        '            "vers": cfg["publish_version"],\n'
        '            "delay_polls": cfg["delay_polls"],\n'
        '        }).encode("utf-8")\n'
        '        req = urllib.request.Request(\n'
        '            cfg["index_url"] + "/_publish",\n'
        '            data=body,\n'
        '            method="POST",\n'
        '            headers={"Content-Type": "application/json"},\n'
        '        )\n'
        '        with urllib.request.urlopen(req, timeout=10):\n'
        '            pass\n'
        '    raise SystemExit(0)\n'
        'sys.stderr.write(f"unexpected cargo invocation: {sys.argv}\\n")\n'
        'raise SystemExit(99)\n',
        encoding='utf-8',
    )
    script.chmod(script.stat().st_mode | stat.S_IXUSR)
    return script


def read_logged_invocations(log_path: Path) -> list[list[str]]:
    if not log_path.exists():
        return []
    return [
        json.loads(line)
        for line in log_path.read_text(encoding='utf-8').splitlines()
        if line.strip()
    ]


class PublishCratesUnitTests(unittest.TestCase):
    """Pure unit tests for sparse-index paths, validation, and topological sorting."""

    def test_sparse_index_paths_cover_all_length_buckets(self):
        cases = (
            ('a', '1/a'),
            ('ab', '2/ab'),
            ('tlx', '3/t/tlx'),
            ('tlx-base', 'tl/x-/tlx-base'),
            ('TLX-Runtime', 'tl/x-/tlx-runtime'),
        )
        for crate, expected in cases:
            with self.subTest(crate=crate):
                self.assertEqual(publish_crates.sparse_index_path(crate), expected)

        for invalid in ('', 'bad/name', '../tlx', 'tlx crate'):
            with self.subTest(invalid=invalid):
                with self.assertRaises(ValueError):
                    publish_crates.sparse_index_path(invalid)

    def test_positive_seconds_validation_rejects_invalid_and_overflow_values(self):
        self.assertEqual(
            publish_crates.parse_positive_seconds('180', flag='--index-timeout', maximum=86400.0),
            180.0,
        )
        for bad in ('0', '-1', 'nan', 'inf', '-inf', 'abc', '1e308', '86401'):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    publish_crates.parse_positive_seconds(
                        bad, flag='--index-timeout', maximum=86400.0
                    )

    def test_resolve_publish_order_rejects_dependency_cycle(self):
        cyclic_meta = {
            'packages': [
                {
                    'name': 'crate-a',
                    'version': '0.2.1',
                    'publish': None,
                    'dependencies': [{'name': 'crate-b', 'kind': None, 'req': '^0.2.1'}],
                },
                {
                    'name': 'crate-b',
                    'version': '0.2.1',
                    'publish': None,
                    'dependencies': [{'name': 'crate-a', 'kind': 'dev', 'req': '^0.2.1'}],
                },
            ]
        }
        with self.assertRaisesRegex(ValueError, 'dependency cycle'):
            publish_crates.resolve_publish_order(cyclic_meta, '0.2.1')

    def test_resolve_publish_order_ignores_unversioned_dev_dep_cycles(self):
        meta = {
            'packages': [
                {
                    'name': 'crate-a',
                    'version': '0.2.1',
                    'publish': None,
                    'dependencies': [{'name': 'crate-b', 'kind': 'dev', 'req': '*'}],
                },
                {
                    'name': 'crate-b',
                    'version': '0.2.1',
                    'publish': None,
                    'dependencies': [{'name': 'crate-a', 'kind': None, 'req': '^0.2.1'}],
                },
            ]
        }
        self.assertEqual(
            publish_crates.resolve_publish_order(meta, '0.2.1'),
            ['crate-a', 'crate-b'],
        )


class PublishCratesIntegrationTests(unittest.TestCase):
    """End-to-end CLI tests against the real workspace and local sparse-index mocks."""

    def setUp(self):
        self._dir = tempdirs.TemporaryDirectory(prefix='tlx-publish-crates-', owner_root=ROOT)
        self.root = Path(self._dir.name)
        self.version = current_workspace_version()
        self.real_metadata = publish_crates.load_workspace_metadata('cargo', str(ROOT / 'Cargo.toml'))

    def tearDown(self):
        self._dir.cleanup()

    def run_cli(self, *args: str, env_overrides: dict[str, str | None] | None = None):
        env = dict(os.environ)
        env.pop('CARGO_REGISTRY_TOKEN', None)
        for key, value in (env_overrides or {}).items():
            if value is None:
                env.pop(key, None)
            else:
                env[key] = value
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )

    def test_real_workspace_dry_run_resolves_11_crates_in_valid_topological_order(self):
        state = SparseIndexState()
        server = SparseIndexServer(state).start()
        self.addCleanup(server.close)

        done = self.run_cli(
            '--version', f'v{self.version}',
            '--manifest-path', str(ROOT / 'Cargo.toml'),
            '--index-url', server.url,
            '--dry-run',
        )
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)

        order = publish_crates.resolve_publish_order(self.real_metadata, self.version)
        self.assertEqual(len(order), 11)
        self.assertNotIn('tlx-testkit', order)
        self.assertEqual(order[-1], 'tlx')
        self.assertLess(order.index('tlx-base'), order.index('tlx-value'))
        self.assertLess(order.index('tlx-base'), order.index('tlx-live'))
        self.assertLess(order.index('tlx-runtime'), order.index('tlx-native'))
        self.assertLess(order.index('tlx-native'), order.index('tlx-compile'))
        self.assertLess(order.index('tlx-compile'), order.index('tlx'))
        self.assertIn(f'publish plan (11 crates for v{self.version}): ' + ', '.join(order), done.stdout)
        self.assertIn('/3/t/tlx', state.requests)
        self.assertIn('/tl/x-/tlx-base', state.requests)

    def test_partial_progress_resume_skips_indexed_crates_and_waits_for_propagation(self):
        order = publish_crates.resolve_publish_order(self.real_metadata, self.version)
        already_published = order[:4]
        remaining = order[4:]

        state = SparseIndexState({crate: [self.version] for crate in already_published})
        server = SparseIndexServer(state).start()
        self.addCleanup(server.close)

        log_path = self.root / 'cargo.log'
        fake_cargo = write_fake_cargo(
            self.root,
            log_path=log_path,
            metadata=self.real_metadata,
            index_url=server.url,
            publish_version=self.version,
            delay_polls=2,
        )
        secret_token = 'cio_test_secret_token_do_not_print'
        done = self.run_cli(
            '--version', self.version,
            '--manifest-path', str(ROOT / 'Cargo.toml'),
            '--index-url', server.url,
            '--cargo', str(fake_cargo),
            '--index-timeout', '5',
            '--poll-interval', '0.02',
            env_overrides={'CARGO_REGISTRY_TOKEN': secret_token},
        )
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertNotIn(secret_token, done.stdout + done.stderr)

        for crate in already_published:
            self.assertIn(f'skip {crate}@{self.version} (already in index)', done.stdout)
        for crate in remaining:
            self.assertIn(f'verified {crate}@{self.version} in sparse index', done.stdout)

        invocations = read_logged_invocations(log_path)
        self.assertEqual(
            invocations[0],
            [
                str(fake_cargo),
                'metadata',
                '--manifest-path',
                str(ROOT / 'Cargo.toml'),
                '--no-deps',
                '--locked',
                '--format-version',
                '1',
            ],
        )
        publish_invocations = invocations[1:]
        self.assertEqual(
            publish_invocations,
            [
                [
                    str(fake_cargo),
                    'publish',
                    '--manifest-path',
                    str(ROOT / 'Cargo.toml'),
                    '--locked',
                    '--no-verify',
                    '-p',
                    crate,
                ]
                for crate in remaining
            ],
        )

    def test_refuses_missing_token_when_not_dry_run(self):
        state = SparseIndexState()
        server = SparseIndexServer(state).start()
        self.addCleanup(server.close)

        log_path = self.root / 'cargo.log'
        fake_cargo = write_fake_cargo(
            self.root, log_path=log_path, metadata=self.real_metadata, index_url=server.url
        )
        done = self.run_cli(
            '--version', self.version,
            '--index-url', server.url,
            '--cargo', str(fake_cargo),
        )
        self.assertEqual(done.returncode, 2, done.stdout + done.stderr)
        self.assertIn('CARGO_REGISTRY_TOKEN', done.stderr)
        self.assertEqual(read_logged_invocations(log_path), [])

    def test_refuses_version_mismatch_against_workspace(self):
        state = SparseIndexState()
        server = SparseIndexServer(state).start()
        self.addCleanup(server.close)

        done = self.run_cli(
            '--version', '9.9.9',
            '--manifest-path', str(ROOT / 'Cargo.toml'),
            '--index-url', server.url,
            '--dry-run',
        )
        self.assertEqual(done.returncode, 2, done.stdout + done.stderr)
        self.assertIn('version mismatch', done.stderr)

    def test_refuses_prerelease_without_flag_and_accepts_with_allow_prerelease(self):
        state = SparseIndexState()
        server = SparseIndexServer(state).start()
        self.addCleanup(server.close)

        pre_version = '0.2.1-rc.1'
        pre_meta = {
            'packages': [
                {'name': 'tlx-base', 'version': pre_version, 'publish': None, 'dependencies': []}
            ]
        }
        log_path = self.root / 'cargo.log'
        fake_cargo = write_fake_cargo(
            self.root, log_path=log_path, metadata=pre_meta, index_url=server.url
        )

        refused = self.run_cli(
            '--version', pre_version,
            '--index-url', server.url,
            '--cargo', str(fake_cargo),
            '--dry-run',
        )
        self.assertEqual(refused.returncode, 2, refused.stdout + refused.stderr)
        self.assertIn('prerelease', refused.stderr)

        allowed = self.run_cli(
            '--version', pre_version,
            '--allow-prerelease',
            '--index-url', server.url,
            '--cargo', str(fake_cargo),
            '--dry-run',
        )
        self.assertEqual(allowed.returncode, 0, allowed.stdout + allowed.stderr)

    def test_refuses_sparse_index_timeout_and_halts_before_dependents(self):
        state = SparseIndexState()
        server = SparseIndexServer(state).start()
        self.addCleanup(server.close)

        log_path = self.root / 'cargo.log'
        fake_cargo = write_fake_cargo(
            self.root,
            log_path=log_path,
            metadata=self.real_metadata,
            index_url=server.url,
            register_on_publish=False,
        )
        done = self.run_cli(
            '--version', self.version,
            '--index-url', server.url,
            '--cargo', str(fake_cargo),
            '--index-timeout', '0.1',
            '--poll-interval', '0.02',
            env_overrides={'CARGO_REGISTRY_TOKEN': 'test-token'},
        )
        self.assertEqual(done.returncode, 1, done.stdout + done.stderr)
        self.assertIn('timed out', done.stderr)
        publish_invocations = [inv for inv in read_logged_invocations(log_path) if inv[1] == 'publish']
        self.assertEqual(len(publish_invocations), 1)

    def test_refuses_cargo_publish_failure_and_halts_before_dependents(self):
        order = publish_crates.resolve_publish_order(self.real_metadata, self.version)
        failing_crate = order[2]

        state = SparseIndexState()
        server = SparseIndexServer(state).start()
        self.addCleanup(server.close)

        log_path = self.root / 'cargo.log'
        fake_cargo = write_fake_cargo(
            self.root,
            log_path=log_path,
            metadata=self.real_metadata,
            index_url=server.url,
            publish_version=self.version,
            fail_crate=failing_crate,
        )
        done = self.run_cli(
            '--version', self.version,
            '--index-url', server.url,
            '--cargo', str(fake_cargo),
            '--index-timeout', '5',
            '--poll-interval', '0.02',
            env_overrides={'CARGO_REGISTRY_TOKEN': 'test-token'},
        )
        self.assertEqual(done.returncode, 1, done.stdout + done.stderr)
        self.assertIn(failing_crate, done.stderr)
        published = [
            inv[inv.index('-p') + 1]
            for inv in read_logged_invocations(log_path)
            if inv[1] == 'publish'
        ]
        self.assertEqual(published, order[:3])

    def test_refuses_http_500_and_malformed_json_from_sparse_index(self):
        state = SparseIndexState()
        server = SparseIndexServer(state).start()
        self.addCleanup(server.close)

        first_crate = publish_crates.resolve_publish_order(self.real_metadata, self.version)[0]
        first_path = '/' + publish_crates.sparse_index_path(first_crate)

        state.forced_status[first_path] = 500
        err_500 = self.run_cli(
            '--version', self.version,
            '--index-url', server.url,
            '--dry-run',
        )
        self.assertEqual(err_500.returncode, 1, err_500.stdout + err_500.stderr)
        self.assertIn('HTTP 500', err_500.stderr)

        state.forced_status.clear()
        state.raw_bodies[first_path] = b'not-valid-json\n'
        err_json = self.run_cli(
            '--version', self.version,
            '--index-url', server.url,
            '--dry-run',
        )
        self.assertEqual(err_json.returncode, 1, err_json.stdout + err_json.stderr)
        self.assertIn('malformed JSON', err_json.stderr)


if __name__ == '__main__':
    unittest.main()
