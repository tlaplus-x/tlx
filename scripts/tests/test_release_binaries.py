"""Verify cargo-binstall metadata and the GitHub Actions release workflow stay aligned."""

from pathlib import Path
import re
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = ROOT / '.github/workflows/release.yml'

EXPECTED_TARGETS = (
    ('x86_64-unknown-linux-gnu', 'ubuntu-24.04'),
    ('aarch64-unknown-linux-gnu', 'ubuntu-24.04-arm'),
    ('aarch64-apple-darwin', 'macos-15'),
)

TEMPLATE_VAR = re.compile(r'\{\s*([A-Za-z0-9_-]+)\s*\}')


def render_binstall(template: str, variables: dict[str, str]) -> str:
    """Substitute `{ var }` placeholders the way cargo-binstall does."""
    def replace(match: re.Match[str]) -> str:
        key = match.group(1)
        if key not in variables:
            raise KeyError(f'unknown binstall template variable: {key}')
        return variables[key]

    return TEMPLATE_VAR.sub(replace, template)


def load_cli_manifest() -> tuple[dict, dict]:
    root_manifest = tomllib.loads((ROOT / 'Cargo.toml').read_text(encoding='utf-8'))
    cli_manifest = tomllib.loads((ROOT / 'crates/tlx-cli/Cargo.toml').read_text(encoding='utf-8'))
    return root_manifest, cli_manifest


def workspace_field(root_manifest: dict, cli_manifest: dict, field: str) -> str:
    value = cli_manifest['package'][field]
    if isinstance(value, dict) and value.get('workspace'):
        return root_manifest['workspace']['package'][field]
    return value


class ReleaseBinariesContract(unittest.TestCase):
    """`crates/tlx-cli/Cargo.toml` binstall metadata and `.github/workflows/release.yml`."""

    def test_binstall_metadata_resolves_to_expected_release_urls_and_bin_paths(self):
        root_manifest, cli_manifest = load_cli_manifest()
        name = cli_manifest['package']['name']
        version = workspace_field(root_manifest, cli_manifest, 'version')
        repo = workspace_field(root_manifest, cli_manifest, 'repository')
        bins = [entry['name'] for entry in cli_manifest.get('bin', ())]
        self.assertEqual(name, 'tlx')
        self.assertEqual(bins, ['tlx'])

        binstall = cli_manifest['package']['metadata']['binstall']
        self.assertEqual(binstall['pkg-fmt'], 'tgz')

        for target, _ in EXPECTED_TARGETS:
            vars_map = {
                'repo': repo,
                'version': version,
                'name': name,
                'target': target,
                'bin': bins[0],
                'binary-ext': '',
            }
            url = render_binstall(binstall['pkg-url'], vars_map)
            bin_dir = render_binstall(binstall['bin-dir'], vars_map)
            self.assertEqual(
                url,
                f'https://github.com/tlaplus-x/tlx/releases/download/v{version}/tlx-{target}-v{version}.tar.gz',
            )
            self.assertEqual(bin_dir, f'tlx-{target}-v{version}/tlx')
            self.assertNotIn('{', url)
            self.assertNotIn('{', bin_dir)

    def test_workflow_matrix_and_publish_assets_match_binstall_contract(self):
        text = WORKFLOW.read_text(encoding='utf-8')
        matrix_pairs = tuple(re.findall(r'-\s+target:\s+(\S+)\n\s+os:\s+(\S+)', text))
        self.assertEqual(matrix_pairs, EXPECTED_TARGETS)

        # Packaging builds the exact directory and archive binstall expects.
        self.assertIn('archive_dir="tlx-${TARGET}-v${VERSION}"', text)
        self.assertIn('archive="${archive_dir}.tar.gz"', text)
        self.assertIn('COPYFILE_DISABLE=1 tar -C dist -czf "dist/${archive}" "${archive_dir}"', text)
        self.assertIn('bin="${smoke_dir}/${archive_dir}/tlx"', text)

        # Publish verifies and uploads all three targets plus SHA256SUMS.
        for target, _ in EXPECTED_TARGETS:
            self.assertIn(f'"tlx-{target}-v${{VERSION}}.tar.gz"', text)
            self.assertIn(f'"dist/tlx-{target}-v${{VERSION}}.tar.gz"', text)
        self.assertIn('"dist/SHA256SUMS"', text)
        self.assertIn('LC_ALL=C sha256sum "${expected[@]}" > SHA256SUMS', text)
        self.assertIn('sha256sum -c SHA256SUMS', text)

    def test_workflow_security_and_release_idempotency(self):
        text = WORKFLOW.read_text(encoding='utf-8')

        # Every action is pinned to a 40-hex commit SHA.
        uses_refs = re.findall(r'uses:\s+([^\s#]+)', text)
        self.assertGreaterEqual(len(uses_refs), 4)
        for ref in uses_refs:
            self.assertRegex(ref, r'^[^@]+@[0-9a-f]{40}$', f'unpinned action: {ref}')

        # Least-privilege permissions: read at top level, write only in publish.
        self.assertIn('\npermissions:\n  contents: read\n', text)
        self.assertEqual(text.count('contents: write'), 1)
        publish_section = text[text.index('\n  publish:'):]
        self.assertIn('contents: write', publish_section)

        # Untrusted inputs are passed through env, never interpolated directly in run blocks.
        run_blocks = re.findall(r'run:\s*\|\n((?:[ \t]+.*\n|\n)+)', text)
        self.assertTrue(run_blocks)
        for block in run_blocks:
            self.assertNotIn('${{ inputs.', block)
            self.assertNotIn('${{ github.ref_name', block)

        # Existing releases receive --clobber uploads without clobbering release notes;
        # missing releases are created.
        self.assertIn('gh release view "$TAG" --repo "$GITHUB_REPOSITORY"', text)
        self.assertIn('gh release upload "$TAG" "${assets[@]}" --clobber --repo "$GITHUB_REPOSITORY"', text)
        self.assertIn('gh release create "$TAG" "${assets[@]}"', text)

    def test_publish_stages_checksummed_installer_and_homebrew_formula(self):
        text = WORKFLOW.read_text(encoding='utf-8')
        publish = text[text.index('\n  publish:'):]

        # The installer and its generator come from the resolved release commit,
        # checked out into a subdirectory so `dist/` survives.
        self.assertIn('ref: ${{ needs.resolve.outputs.sha }}', publish)
        self.assertIn('sparse-checkout: |', publish)
        self.assertIn('scripts/install.sh', publish)
        self.assertIn('scripts/render_homebrew_formula.py', publish)
        self.assertIn('path: src', publish)
        self.assertIn('EXPECTED_SHA: ${{ needs.resolve.outputs.sha }}', publish)
        self.assertIn('actual="$(git -C src rev-parse HEAD)"', publish)

        # The installer is staged, syntax-checked and checksummed with the archives.
        staged = publish.index('cp src/scripts/install.sh dist/tlx-installer.sh')
        self.assertLess(staged, publish.index('chmod 0755 dist/tlx-installer.sh'))
        self.assertLess(staged, publish.index('sh -n dist/tlx-installer.sh'))
        self.assertLess(staged, publish.index('LC_ALL=C sha256sum'))
        self.assertIn('"tlx-installer.sh"', publish)

        # The formula is rendered from the same SHA256SUMS after checksumming.
        rendered = publish.index('python3 src/scripts/render_homebrew_formula.py')
        self.assertLess(publish.index('LC_ALL=C sha256sum'), rendered)
        self.assertIn('--sha256sums dist/SHA256SUMS', publish)
        self.assertIn('--output dist/tlx.rb', publish)

        # Both derived assets are uploaded beside the archives and the digests.
        self.assertIn('"dist/tlx-installer.sh"', publish)
        self.assertIn('"dist/tlx.rb"', publish)

    def test_workflow_tag_regex_accepts_semver_and_rejects_malformed_tags(self):
        text = WORKFLOW.read_text(encoding='utf-8')
        match = re.search(r'\[\[ ! "\$tag" =~ (.+?) \]\]', text)
        self.assertIsNotNone(match)
        pattern = re.compile(match.group(1).strip())

        for valid in ('v0.1.2', 'v1.0.0', 'v0.2.0-rc.1', 'v1.2.3-alpha-1'):
            with self.subTest(valid=valid):
                self.assertRegex(valid, pattern)

        for invalid in ('', '0.1.2', 'v0.1', 'v0.1.2+build', 'v0.1.2;id', 'refs/tags/v0.1.2', 'v1.2.3/foo'):
            with self.subTest(invalid=invalid):
                self.assertNotRegex(invalid, pattern)

    def test_workflow_version_check_accepts_matching_tag_and_rejects_mismatch(self):
        import subprocess
        import sys
        import textwrap

        text = WORKFLOW.read_text(encoding='utf-8')
        match = re.search(r"python3 - \"\$sha\" \"\$version\" <<'PY'\n(.*?)\n[ \t]+PY", text, re.S)
        self.assertIsNotNone(match)
        script = textwrap.dedent(match.group(1))

        root_manifest, cli_manifest = load_cli_manifest()
        version = workspace_field(root_manifest, cli_manifest, 'version')
        head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()

        ok = subprocess.run([sys.executable, '-c', script, head, version], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        bad = subprocess.run([sys.executable, '-c', script, head, '9.9.9'], cwd=ROOT, capture_output=True, text=True)
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn('does not match', bad.stderr)


if __name__ == '__main__':
    unittest.main()
