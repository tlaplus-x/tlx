"""Tests for the Homebrew tap formula renderer and parser.

`scripts/render_homebrew_formula.py` owns the formula layout and the pinned
release digests published to `tlaplus-x/homebrew-tap`, and `--check` verifies
rendered output byte for byte. Every refusal row drives the public entrypoint
with a bad SHA256SUMS or version and confirms nothing is written (HARNESS-11).
"""

import shutil
import subprocess
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import render_homebrew_formula
import tempdirs

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / 'scripts/render_homebrew_formula.py'

#: Fixed golden test vectors for renderer unit and refusal tests (CODE-21).
VERSION = '0.2.0'
TAG = 'v0.2.0'
DIGESTS = {
    'aarch64-apple-darwin': 'c8b7c7cd8b0f795f211fb1181a6f57b7c8c748ec5b93c4d4e7f84a4c502a1e5a',
    'aarch64-unknown-linux-gnu': '8c4f4be4c1fbe95716c9c04974fe2d0707cccd9f942284774cb998a3aa3cc579',
    'x86_64-unknown-linux-gnu': '010f3c6b6ee6485da2a343e98a5a7b7704f8f1667bafffb3e97e9aed982d0483',
}


def release_name(target, version=VERSION):
    """The release archive name for `target`, as the workflow publishes it."""
    return f'tlx-{target}-v{version}.tar.gz'


def sums_text(digests=DIGESTS, version=VERSION):
    """A release SHA256SUMS body for the given target digests."""
    return ''.join(
        f'{digest}  {release_name(target, version)}\n'
        for target, digest in digests.items()
    )


class HomebrewFormulaTests(unittest.TestCase):
    """`render_homebrew_formula.py` and the rendered Homebrew tap formula."""

    def setUp(self):
        self._directory = tempdirs.TemporaryDirectory(prefix='tlx-formula-', owner_root=ROOT)
        self.root = Path(self._directory.name)
        self.sums = self.root / 'SHA256SUMS'
        self.sums.write_text(sums_text(), encoding='utf-8')
        self.output = self.root / 'tlx.rb'

    def tearDown(self):
        self._directory.cleanup()

    def run_renderer(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, cwd=ROOT, timeout=120,
        )

    def render(self, *extra):
        return self.run_renderer(
            '--version', VERSION, '--sha256sums', str(self.sums),
            '--output', str(self.output), *extra)

    def test_rendered_formula_round_trips_through_parser_and_check(self):
        rendered_text = render_homebrew_formula.render_formula(
            VERSION,
            'tlaplus-x/tlx',
            {release_name(target, VERSION): digest for target, digest in DIGESTS.items()},
        )
        self.output.write_text(rendered_text, encoding='utf-8')
        parsed_version, parsed_digests = render_homebrew_formula.parse_rendered_formula(
            self.output.read_text(encoding='utf-8')
        )
        self.assertEqual(parsed_version, VERSION)
        self.assertEqual(parsed_digests, DIGESTS)

        parsed_sums = self.root / 'PARSED_SHA256SUMS'
        parsed_sums.write_text(
            sums_text(parsed_digests, version=parsed_version), encoding='utf-8'
        )
        done = self.run_renderer(
            '--version', f'v{parsed_version}', '--sha256sums', str(parsed_sums),
            '--output', str(self.output), '--check')
        self.assertEqual(done.returncode, 0, done.stderr)

    def test_cli_reproduces_render_formula_byte_for_byte(self):
        expected = render_homebrew_formula.render_formula(
            VERSION,
            'tlaplus-x/tlx',
            {release_name(target, VERSION): digest for target, digest in DIGESTS.items()},
        ).encode('utf-8')
        done = self.render()
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(self.output.read_bytes(), expected)

    def test_parse_rendered_formula_accepts_valid_versions_and_refuses_malformed(self):
        for ver, digests in (
            (VERSION, DIGESTS),
            ('0.2.1', {
                'aarch64-apple-darwin': 'a' * 64,
                'aarch64-unknown-linux-gnu': 'b' * 64,
                'x86_64-unknown-linux-gnu': 'c' * 64,
            }),
        ):
            with self.subTest(version=ver):
                rendered = render_homebrew_formula.render_formula(
                    ver,
                    'tlaplus-x/tlx',
                    {release_name(t, ver): d for t, d in digests.items()},
                )
                parsed_ver, parsed_digests = render_homebrew_formula.parse_rendered_formula(rendered)
                self.assertEqual(parsed_ver, ver)
                self.assertEqual(parsed_digests, digests)

        valid_text = render_homebrew_formula.render_formula(
            VERSION,
            'tlaplus-x/tlx',
            {release_name(t, VERSION): d for t, d in DIGESTS.items()},
        )
        with self.subTest(case='missing-version'):
            no_ver = '\n'.join(
                line for line in valid_text.splitlines() if 'version "' not in line
            )
            with self.assertRaises(ValueError):
                render_homebrew_formula.parse_rendered_formula(no_ver)

        with self.subTest(case='version-mismatch-in-url'):
            mismatched = valid_text.replace('version "0.2.0"', 'version "0.2.1"')
            with self.assertRaises(ValueError):
                render_homebrew_formula.parse_rendered_formula(mismatched)

        with self.subTest(case='missing-target'):
            missing_target = valid_text.replace('aarch64-apple-darwin', 'unknown-target')
            with self.assertRaises(ValueError):
                render_homebrew_formula.parse_rendered_formula(missing_target)

        with self.subTest(case='malformed-digest'):
            bad_digest = valid_text.replace(DIGESTS['aarch64-apple-darwin'], 'not-a-hex-digest')
            with self.assertRaises(ValueError):
                render_homebrew_formula.parse_rendered_formula(bad_digest)

    def test_rendered_formula_declares_every_platform_and_pinned_digest(self):
        done = self.render()
        self.assertEqual(done.returncode, 0, done.stderr)
        text = self.output.read_text(encoding='utf-8')
        for required in ('class Tlx < Formula', 'license "MIT"', 'on_macos do',
                         'on_linux do', 'on_intel', 'def install',
                         'bin.install "tlx"', 'test do', '#{bin}/tlx check Spec.tla',
                         'Model checking completed. No error has been found.'):
            with self.subTest(required=required):
                self.assertIn(required, text)
        for target, digest in DIGESTS.items():
            with self.subTest(target=target):
                self.assertIn(f'/download/{TAG}/{release_name(target)}"', text)
                self.assertIn(f'sha256 "{digest}"', text)

    def test_formula_is_valid_ruby_when_ruby_is_installed(self):
        ruby = shutil.which('ruby')
        if ruby is None:
            self.skipTest('ruby is not installed')
        rendered = self.render()
        self.assertEqual(rendered.returncode, 0, rendered.stderr)
        done = subprocess.run([ruby, '-c', str(self.output)], capture_output=True,
                              text=True, timeout=120)
        self.assertEqual(done.returncode, 0, done.stderr)

    def test_check_fails_then_repair_passes(self):
        initial = self.render()
        self.assertEqual(initial.returncode, 0, initial.stderr)
        self.output.write_bytes(self.output.read_bytes() + b'\n# stale copy\n')

        stale = self.render('--check')
        self.assertEqual(stale.returncode, 1, stale.stderr)
        self.assertIn('out of date', stale.stderr)
        self.assertTrue(self.output.read_bytes().endswith(b'# stale copy\n'))

        repaired = self.render()
        self.assertEqual(repaired.returncode, 0, repaired.stderr)
        fresh = self.render('--check')
        self.assertEqual(fresh.returncode, 0, fresh.stderr)

    def test_check_reports_a_missing_output_file_as_drift(self):
        done = self.render('--check')
        self.assertEqual(done.returncode, 1, done.stderr)

    def test_missing_target_entry_is_refused(self):
        self.sums.write_text(sums_text(
            {target: digest for target, digest in DIGESTS.items()
             if target != 'aarch64-apple-darwin'}), encoding='utf-8')
        done = self.render()
        self.assertEqual(done.returncode, 2, done.stderr)
        self.assertIn(release_name('aarch64-apple-darwin'), done.stderr)
        self.assertFalse(self.output.exists())

    def test_truncated_or_non_hex_digest_is_refused(self):
        for label, digest in (
            ('truncated', 'c8b7c7cd8b0f795f211fb1181a6f57b7c8c748ec5b93c4d4e7f84a4c502a1e5'),
            ('non-hex', 'z' * 64),
        ):
            with self.subTest(case=label):
                broken = dict(DIGESTS, **{'aarch64-apple-darwin': digest})
                self.sums.write_text(sums_text(broken), encoding='utf-8')
                done = self.render()
                self.assertEqual(done.returncode, 2, done.stderr)
                self.assertIn('malformed digest', done.stderr)
                self.assertFalse(self.output.exists())

    def test_invalid_version_or_repository_is_refused(self):
        for args in (('--version', '../0.2.0'), ('--version', '0.2'),
                     ('--version', '0.2.0.1')):
            with self.subTest(args=args):
                done = self.run_renderer(
                    *args, '--sha256sums', str(self.sums), '--output', str(self.output))
                self.assertEqual(done.returncode, 2, done.stderr)
                self.assertFalse(self.output.exists())
        done = self.run_renderer(
            '--version', VERSION, '--sha256sums', str(self.sums),
            '--output', str(self.output), '--repo', 'no-slash')
        self.assertEqual(done.returncode, 2, done.stderr)
        self.assertFalse(self.output.exists())


if __name__ == '__main__':
    unittest.main()
