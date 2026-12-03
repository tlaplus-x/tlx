"""End-to-end tests for `scripts/install.sh`, the POSIX release installer.

A local HTTP server publishes synthetic release archives, a `SHA256SUMS` file
and the `releases/latest` redirect, while `uname` / `ldd` shims on `PATH` record
their complete argv (HARNESS-22) and report one platform. Every refusal row
proves a bad input fails before `--dir/tlx` is created or replaced
(HARNESS-10, HARNESS-11).
"""

import hashlib
import http.server
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import threading
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import tempdirs

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / 'scripts/install.sh'

VERSION = '0.2.0'
TAG = 'v0.2.0'
REPO = 'tlaplus-x/tlx'
TARGETS = ('aarch64-apple-darwin', 'aarch64-unknown-linux-gnu', 'x86_64-unknown-linux-gnu')
GLIBC = 'ldd (Ubuntu GLIBC 2.39-0ubuntu8.3) 2.39'
MUSL = 'musl libc (x86_64)'

#: The stub `tlx` every synthetic archive carries; `check -h` succeeds silently.
STUB = b'#!/bin/sh\nexit 0\n'


def release_name(target, version=VERSION):
    """The release archive name for `target`, as the workflow publishes it."""
    return f'tlx-{target}-v{version}.tar.gz'


def archive_bytes(target, version=VERSION):
    """A `.tar.gz` holding `tlx-<target>-v<version>/tlx` with an executable stub."""
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode='w:gz') as archive:
        info = tarfile.TarInfo(f'tlx-{target}-v{version}/tlx')
        info.size = len(STUB)
        info.mode = 0o755
        archive.addfile(info, io.BytesIO(STUB))
    return buffer.getvalue()


class _Handler(http.server.BaseHTTPRequestHandler):
    """Serve the routes the current test registered, over GET and HEAD."""

    def do_GET(self):
        self._respond()

    def do_HEAD(self):
        self._respond()

    def _respond(self):
        self.server.requests.append((self.command, self.path))
        route = self.server.routes.get(self.path)
        if route is None:
            self.send_error(404)
            return
        status, headers, body = route
        self.send_response(status)
        for name, value in headers:
            self.send_header(name, value)
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        if self.command != 'HEAD':
            self.wfile.write(body)

    def log_message(self, fmt, *args):
        """Keep the test output clean; requests are asserted from `server.requests`."""


class _Server(http.server.ThreadingHTTPServer):
    daemon_threads = True


class InstallerTests(unittest.TestCase):
    """`scripts/install.sh` against a local release server and fake platform tools."""

    @classmethod
    def setUpClass(cls):
        cls.server = _Server(('127.0.0.1', 0), _Handler)
        cls.server.routes = {}
        cls.server.requests = []
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()
        cls.base_url = f'http://127.0.0.1:{cls.server.server_address[1]}'

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()
        cls.thread.join(timeout=5)

    def setUp(self):
        self._directory = tempdirs.TemporaryDirectory(prefix='tlx-installer-', owner_root=ROOT)
        self.root = Path(self._directory.name)
        self.home = self.root / 'home'
        self.home.mkdir()
        self.bin = self.root / 'bin'
        self.bin.mkdir()
        self.log = self.root / 'invocations.jsonl'
        self.tmp = self.root / 'tmp'
        self.tmp.mkdir()
        self.install_dir = self.root / 'install'
        self.server.routes = {}
        self.server.requests = []

    def tearDown(self):
        self._directory.cleanup()

    # -- fixtures -----------------------------------------------------------

    def _shim(self, name, body):
        """Write an executable `name` that appends its full argv to the JSONL log."""
        lines = [
            '#!/bin/sh',
            "python3 -c 'import json,sys; "
            "sys.stdout.write(json.dumps(sys.argv[1:])+\"\\n\")' "
            f"\"$0\" \"$@\" >> '{self.log}'",
        ] + body
        path = self.bin / name
        path.write_text('\n'.join(lines) + '\n', encoding='utf-8')
        path.chmod(0o755)

    def install_shims(self, os_name, machine, ldd_output=None):
        """Report one `uname -s` / `uname -m` pair and an optional `ldd --version`."""
        self._shim('uname', [
            'case "$1" in',
            f"    -s) printf '%s\\n' '{os_name}' ;;",
            f"    -m) printf '%s\\n' '{machine}' ;;",
            "    *) printf '%s\\n' 'uname: unsupported invocation' >&2; exit 1 ;;",
            'esac',
        ])
        ldd = self.bin / 'ldd'
        if ldd_output is None:
            ldd.unlink(missing_ok=True)
        else:
            self._shim('ldd', [f"printf '%s\\n' '{ldd_output}'"])

    def serve_release(self, archives=None, sums_text=None):
        """Publish archives, SHA256SUMS and the `latest` redirect for this test."""
        archives = archives if archives is not None else {
            target: archive_bytes(target) for target in TARGETS
        }
        if sums_text is None:
            sums_text = ''.join(
                f'{hashlib.sha256(data).hexdigest()}  {release_name(target)}\n'
                for target, data in archives.items()
            )
        for target, data in archives.items():
            self.server.routes[
                f'/{REPO}/releases/download/{TAG}/{release_name(target)}'
            ] = (200, (), data)
        self.server.routes[f'/{REPO}/releases/download/{TAG}/SHA256SUMS'] = (
            200, (), sums_text.encode('utf-8'))
        self.server.routes[f'/{REPO}/releases/latest'] = (
            302, (('Location', f'/{REPO}/releases/tag/{TAG}'),), b'')
        self.server.routes[f'/{REPO}/releases/tag/{TAG}'] = (200, (), b'')

    # -- helpers ------------------------------------------------------------

    def env(self):
        env = {
            key: value for key, value in os.environ.items()
            if key.lower() not in ('http_proxy', 'https_proxy', 'all_proxy', 'no_proxy')
        }
        env.update({
            'HOME': str(self.home),
            'TMPDIR': str(self.tmp),
            'PATH': str(self.bin) + os.pathsep + os.environ['PATH'],
        })
        return env

    def run_raw(self, *args):
        return subprocess.run(
            ['sh', str(SCRIPT), *args],
            capture_output=True, text=True, env=self.env(), cwd=ROOT, timeout=120,
        )

    def install(self, *args):
        return self.run_raw(
            '--base-url', self.base_url, '--dir', str(self.install_dir), *args)

    def invocations(self):
        if not self.log.exists():
            return []
        return [json.loads(line) for line in self.log.read_text(encoding='utf-8').splitlines()
                if line.strip()]

    def requests(self):
        return [path for _, path in self.server.requests]

    # -- contract -----------------------------------------------------------

    def test_script_is_valid_posix_sh(self):
        done = subprocess.run(['sh', '-n', str(SCRIPT)], capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)
        if shutil.which('dash'):
            done = subprocess.run(['dash', '-n', str(SCRIPT)], capture_output=True, text=True)
            self.assertEqual(done.returncode, 0, done.stderr)

    def test_help_prints_usage_and_exits_zero(self):
        done = self.run_raw('--help')
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn('Usage:', done.stdout)
        self.assertEqual(self.invocations(), [], 'help must not probe the platform')

    def test_unknown_option_or_missing_value_exits_two(self):
        for args in (('--bogus',), ('--version',), ('--dir',), ('--repo',),
                     ('--base-url',), ('stray',)):
            with self.subTest(args=args):
                done = self.run_raw(*args)
                self.assertEqual(done.returncode, 2, done.stderr)
                self.assertTrue(done.stderr.strip())
                self.assertEqual(self.invocations(), [])

    def test_darwin_arm64_installs_pinned_version(self):
        self.install_shims('Darwin', 'arm64')
        self.serve_release()

        done = self.install('--version', 'v0.2.0')

        self.assertEqual(done.returncode, 0, done.stderr)
        installed = self.install_dir / 'tlx'
        self.assertEqual(installed.read_bytes(), STUB)
        self.assertTrue(os.access(installed, os.X_OK))
        self.assertIn(f'Installed tlx {TAG} to {installed}', done.stdout)
        self.assertIn(f'Add {self.install_dir} to your PATH', done.stderr)
        self.assertEqual(self.invocations(), [
            [str(self.bin / 'uname'), '-s'],
            [str(self.bin / 'uname'), '-m'],
        ])
        self.assertFalse(
            any(path.endswith('/releases/latest') for path in self.requests()),
            'a pinned version must not resolve the latest release',
        )
        self.assertIn(
            f'/{REPO}/releases/download/{TAG}/{release_name("aarch64-apple-darwin")}',
            self.requests(),
        )
        self.assertEqual(list(self.tmp.iterdir()), [], 'the staging directory is cleaned up')

    def test_linux_x86_64_accepts_bare_version(self):
        self.install_shims('Linux', 'x86_64', ldd_output=GLIBC)
        self.serve_release()

        done = self.install('--version', '0.2.0')

        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual((self.install_dir / 'tlx').read_bytes(), STUB)
        self.assertEqual(self.invocations(), [
            [str(self.bin / 'uname'), '-s'],
            [str(self.bin / 'uname'), '-m'],
            [str(self.bin / 'ldd'), '--version'],
        ])

    def test_linux_arm64_latest_uses_redirect_and_default_directory(self):
        self.install_shims('Linux', 'aarch64', ldd_output=GLIBC)
        self.serve_release()

        done = self.run_raw('--base-url', self.base_url)

        self.assertEqual(done.returncode, 0, done.stderr)
        installed = self.home / '.local' / 'bin' / 'tlx'
        self.assertEqual(installed.read_bytes(), STUB)
        self.assertIn(f'Installed tlx {TAG} to {installed}', done.stdout)
        self.assertIn(f'/{REPO}/releases/latest', self.requests())
        self.assertIn(
            f'/{REPO}/releases/download/{TAG}/{release_name("aarch64-unknown-linux-gnu")}',
            self.requests(),
        )

    def test_file_base_url_supports_offline_pinned_install(self):
        self.install_shims('Linux', 'x86_64', ldd_output=GLIBC)
        target = 'x86_64-unknown-linux-gnu'
        data = archive_bytes(target)
        mirror = self.root / 'mirror' / REPO / 'releases' / 'download' / TAG
        mirror.mkdir(parents=True)
        (mirror / release_name(target)).write_bytes(data)
        (mirror / 'SHA256SUMS').write_text(
            f'{hashlib.sha256(data).hexdigest()}  {release_name(target)}\n', encoding='utf-8')

        done = self.run_raw(
            '--base-url', f'file://{self.root / "mirror"}',
            '--dir', str(self.install_dir), '--version', TAG)

        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual((self.install_dir / 'tlx').read_bytes(), STUB)

    def test_tampered_checksums_leave_existing_binary_untouched(self):
        self.install_shims('Linux', 'x86_64', ldd_output=GLIBC)
        name = release_name('x86_64-unknown-linux-gnu')
        archive = archive_bytes('x86_64-unknown-linux-gnu')
        wrong = hashlib.sha256(b'not the published archive').hexdigest()
        self.serve_release(
            archives={'x86_64-unknown-linux-gnu': archive},
            sums_text=f'{wrong}  {name}\n',
        )
        self.install_dir.mkdir()
        sentinel = self.install_dir / 'tlx'
        sentinel.write_bytes(b'existing binary')
        sentinel.chmod(0o755)

        done = self.install('--version', TAG)

        self.assertNotEqual(done.returncode, 0)
        self.assertIn('checksum mismatch', done.stderr)
        self.assertEqual(sentinel.read_bytes(), b'existing binary')
        self.assertEqual([entry.name for entry in self.install_dir.iterdir()], ['tlx'])

    def test_staging_path_is_allocated_not_predicted(self):
        # `exec` keeps the PID, so this wrapper's $$ is the PID install.sh runs
        # under. A previous installer derived its staging name from that PID and
        # removed it on failure; a path this run never created must survive.
        self.install_shims('Linux', 'x86_64', ldd_output=GLIBC)
        name = release_name('x86_64-unknown-linux-gnu')
        archive = archive_bytes('x86_64-unknown-linux-gnu')
        wrong = hashlib.sha256(b'not the published archive').hexdigest()
        self.serve_release(
            archives={'x86_64-unknown-linux-gnu': archive},
            sums_text=f'{wrong}  {name}\n',
        )
        self.install_dir.mkdir()
        staged_path_file = self.root / 'staged-path.txt'
        wrapper = self.root / 'run-installer.sh'
        wrapper.write_text(
            '#!/bin/sh\n'
            'pid=$$\n'
            f'staged="{self.install_dir}/.tlx.tmp.$pid"\n'
            'printf "%s" "preexisting staging file" > "$staged"\n'
            f'printf "%s" "$staged" > "{staged_path_file}"\n'
            f'exec sh "{SCRIPT}" --base-url "{self.base_url}" --dir "{self.install_dir}"'
            f' --version "{TAG}"\n',
            encoding='utf-8')

        done = subprocess.run(['sh', str(wrapper)], capture_output=True, text=True,
                              env=self.env(), cwd=ROOT, timeout=120)

        self.assertNotEqual(done.returncode, 0)
        self.assertIn('checksum mismatch', done.stderr)
        predicted = Path(staged_path_file.read_text(encoding='utf-8'))
        self.assertTrue(
            predicted.exists(),
            'a failed install must not remove a staging path it did not create',
        )
        self.assertEqual(predicted.read_bytes(), b'preexisting staging file')
        self.assertEqual([entry.name for entry in self.install_dir.iterdir()],
                         [predicted.name])

    def test_corrupt_archive_is_refused_before_unpacking(self):
        self.install_shims('Linux', 'x86_64', ldd_output=GLIBC)
        name = release_name('x86_64-unknown-linux-gnu')
        good = archive_bytes('x86_64-unknown-linux-gnu')
        self.serve_release(
            archives={'x86_64-unknown-linux-gnu': b'not a tarball'},
            sums_text=f'{hashlib.sha256(good).hexdigest()}  {name}\n',
        )

        done = self.install('--version', TAG)

        self.assertNotEqual(done.returncode, 0)
        self.assertIn('checksum mismatch', done.stderr)
        self.assertFalse((self.install_dir / 'tlx').exists())

    def test_missing_or_malformed_checksum_entry_is_refused(self):
        self.install_shims('Linux', 'x86_64', ldd_output=GLIBC)
        name = release_name('x86_64-unknown-linux-gnu')
        archive = archive_bytes('x86_64-unknown-linux-gnu')
        cases = {
            'missing': f'{hashlib.sha256(archive).hexdigest()}  unrelated.tar.gz\n',
            'truncated': f'{hashlib.sha256(archive).hexdigest()[:63]}  {name}\n',
            'non-hex': f'{"z" * 64}  {name}\n',
        }
        for label, sums_text in cases.items():
            with self.subTest(case=label):
                self.serve_release(
                    archives={'x86_64-unknown-linux-gnu': archive}, sums_text=sums_text)
                done = self.install('--version', TAG)
                self.assertNotEqual(done.returncode, 0)
                self.assertTrue(done.stderr.strip())
                self.assertFalse((self.install_dir / 'tlx').exists())

    def test_unsupported_platforms_exit_two_before_downloading(self):
        cases = (
            ('Darwin', 'x86_64', None, 'Darwin/x86_64'),
            ('MINGW64_NT', 'x86_64', None, 'MINGW64_NT/x86_64'),
            ('FreeBSD', 'amd64', None, 'FreeBSD/amd64'),
            ('Linux', 'riscv64', GLIBC, 'Linux/riscv64'),
        )
        self.serve_release()
        for os_name, machine, ldd_output, expected in cases:
            with self.subTest(platform=f'{os_name}/{machine}'):
                self.install_shims(os_name, machine, ldd_output=ldd_output)
                done = self.install('--version', TAG)
                self.assertEqual(done.returncode, 2, done.stderr)
                self.assertIn(expected, done.stderr)
                self.assertEqual(self.requests(), [], 'the platform check precedes any download')
                self.assertFalse((self.install_dir / 'tlx').exists())

    def test_musl_linux_is_refused_before_downloading(self):
        self.install_shims('Linux', 'x86_64', ldd_output=MUSL)
        self.serve_release()

        done = self.install('--version', TAG)

        self.assertEqual(done.returncode, 2, done.stderr)
        self.assertIn('glibc', done.stderr)
        self.assertIn('cargo install tlx', done.stderr)
        self.assertEqual(self.requests(), [])

    def test_malformed_version_and_repository_exit_two(self):
        for args in (('--version', '../evil'), ('--version', 'v1.2'),
                     ('--version', '1.2.3.4'), ('--version', 'latest/../x'),
                     ('--repo', 'no-slash'), ('--repo', 'a/b/c'), ('--dir', '')):
            with self.subTest(args=args):
                done = self.run_raw(*args)
                self.assertEqual(done.returncode, 2, done.stderr)
                self.assertEqual(self.invocations(), [], 'validation precedes platform probing')
                self.assertEqual(self.requests(), [])


if __name__ == '__main__':
    unittest.main()
