#!/usr/bin/env python3
"""Render the Homebrew tap formula for a tlx release from its SHA256SUMS.

This module is the single owner of the formula layout: both ``Formula/tlx.rb``
in ``tlaplus-x/homebrew-tap`` and the ``tlx.rb`` release asset are produced by
it from the digests of one published release, so the tap copy cannot drift from
the release it claims (DOC-04, HARNESS-01). ``--check`` compares a file with the
rendered text byte for byte.

The parser is built and ``parse_args`` runs before any filesystem access so the
documented-command contract (``scripts/cli_contract.py``) can read the accepted
options without the module doing work first (HARNESS-02).
"""

import argparse
from pathlib import Path
import re
import sys

#: An optional ``v`` prefix plus strict semantic version, prerelease tag included.
VERSION_RE = re.compile(r'^v?(?P<version>[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.-]+)?)$')
#: The ``OWNER/REPO`` shape the release URLs are built from.
REPO_RE = re.compile(r'^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$')
#: A lowercase SHA-256 digest, as ``sha256sum`` prints it and Homebrew consumes it.
DIGEST_RE = re.compile(r'^[0-9a-f]{64}$')
#: Formula ``version "..."`` declaration line.
FORMULA_VERSION_RE = re.compile(r'^\s*version\s+"([^"]+)"\s*$', re.MULTILINE)
#: Adjacent ``url`` + ``sha256`` lines for one release archive in a rendered formula.
FORMULA_SOURCE_RE = re.compile(
    r'^\s*url\s+"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+'
    r'/releases/download/v(?P<tag_ver>[^/]+)/tlx-(?P<target>[A-Za-z0-9_-]+)'
    r'-v(?P<file_ver>[^"]+)\.tar\.gz"\s*\n'
    r'\s*sha256\s+"(?P<digest>[^"]+)"\s*$',
    re.MULTILINE,
)

#: Release target -> (Homebrew platform, Homebrew CPU) for every published archive.
ARCHIVES = (
    ('aarch64-apple-darwin', 'macos', 'arm'),
    ('aarch64-unknown-linux-gnu', 'linux', 'arm'),
    ('x86_64-unknown-linux-gnu', 'linux', 'intel'),
)

#: The two-state model the formula's ``test do`` block checks.
TEST_SPEC = """---- MODULE Spec ----
VARIABLE b
Init == b = FALSE
Next == b' = ~b
====
"""

TEST_CFG = """INIT Init
NEXT Next
"""

#: The success line the formula's ``test do`` block asserts.
SUCCESS_LINE = 'Model checking completed. No error has been found.'


def archive_name(target, version):
    """The release archive for one target at one version."""
    return f'tlx-{target}-v{version}.tar.gz'


def build_parser():
    """The command line this module accepts; it touches no file."""
    parser = argparse.ArgumentParser(
        description='Render the tlx Homebrew formula from a release SHA256SUMS file.',
    )
    parser.add_argument('--version', required=True,
                        help='release version, with or without a leading v (X.Y.Z)')
    parser.add_argument('--sha256sums', required=True,
                        help='path to the release SHA256SUMS file')
    parser.add_argument('--repo', default='tlaplus-x/tlx',
                        help='GitHub repository that hosts the release (OWNER/REPO)')
    parser.add_argument('--output', required=True,
                        help='formula path to write, or to compare with --check')
    parser.add_argument('--check', action='store_true',
                        help='verify that --output is current instead of writing it')
    return parser


def normalize_version(value):
    """The bare ``X.Y.Z`` version of ``value``; a refusal raises ``ValueError``."""
    match = VERSION_RE.match(value)
    if match is None:
        raise ValueError(f'invalid --version {value!r} (expected X.Y.Z)')
    return match.group('version')


def parse_sha256sums(text, version):
    """The three release archive digests for ``version`` from ``text``.

    Every required archive must carry a 64-hex digest; a missing line or a
    truncated or non-hex digest is refused instead of rendering a formula with
    an unverifiable source.
    """
    wanted = {archive_name(target, version) for target, _, _ in ARCHIVES}
    digests = {}
    for line in text.splitlines():
        fields = line.split()
        if len(fields) < 2:
            continue
        name = fields[1].lstrip('*')
        if name in wanted:
            digests[name] = fields[0].lower()

    for target, _, _ in ARCHIVES:
        name = archive_name(target, version)
        digest = digests.get(name)
        if digest is None:
            raise ValueError(f'SHA256SUMS has no entry for {name}')
        if DIGEST_RE.match(digest) is None:
            raise ValueError(f'SHA256SUMS has a malformed digest for {name}: {digest!r}')
    return digests


def parse_rendered_formula(text: str) -> tuple[str, dict[str, str]]:
    """Extract ``(version, {target: sha256})`` from a ``tlaplus-x/homebrew-tap`` ``Formula/tlx.rb``.

    Refuses missing/duplicate version lines, mismatched archive versions,
    unknown or duplicate targets, missing targets, or malformed SHA-256 digests.
    """
    version_matches = FORMULA_VERSION_RE.findall(text)
    if len(version_matches) != 1:
        raise ValueError(
            f'expected exactly 1 formula version line, found {len(version_matches)}'
        )
    version = normalize_version(version_matches[0])

    expected_targets = {target for target, _, _ in ARCHIVES}
    digests: dict[str, str] = {}
    for match in FORMULA_SOURCE_RE.finditer(text):
        target = match.group('target')
        tag_ver = match.group('tag_ver')
        file_ver = match.group('file_ver')
        digest = match.group('digest')
        if tag_ver != version or file_ver != version:
            raise ValueError(
                f'formula URL version mismatch for {target}: '
                f'tag v{tag_ver} / file v{file_ver} != formula version {version}'
            )
        if target not in expected_targets:
            raise ValueError(f'unexpected formula target {target!r}')
        if target in digests:
            raise ValueError(f'duplicate formula target {target!r}')
        if DIGEST_RE.match(digest) is None:
            raise ValueError(f'malformed formula sha256 for {target}: {digest!r}')
        digests[target] = digest

    missing = [target for target, _, _ in ARCHIVES if target not in digests]
    if missing:
        raise ValueError('formula missing target digest(s): ' + ', '.join(missing))

    return version, digests


def _source(lines, indent, target, base_url, digests, version):
    """Append one ``url``/``sha256`` pair at ``indent`` levels of two spaces."""
    pad = '  ' * indent
    name = archive_name(target, version)
    lines.append(f'{pad}url "{base_url}/{name}"')
    lines.append(f'{pad}sha256 "{digests[name]}"')


def render_formula(version, repo, digests):
    """The complete formula text for one version and its archive digests."""
    base_url = f'https://github.com/{repo}/releases/download/v{version}'
    lines = [
        '# This formula is generated by scripts/render_homebrew_formula.py from a',
        '# released SHA256SUMS file; regenerate it instead of editing it by hand.',
        'class Tlx < Formula',
        '  desc "Compiled TLA+ model checker"',
        f'  homepage "https://github.com/{repo}"',
        f'  version "{version}"',
        '  license "MIT"',
        '',
        '  on_macos do',
        '    on_arm do',
    ]
    _source(lines, 3, 'aarch64-apple-darwin', base_url, digests, version)
    lines += [
        '    end',
        '  end',
        '',
        '  on_linux do',
        '    on_arm do',
    ]
    _source(lines, 3, 'aarch64-unknown-linux-gnu', base_url, digests, version)
    lines += [
        '    end',
        '',
        '    on_intel do',
    ]
    _source(lines, 3, 'x86_64-unknown-linux-gnu', base_url, digests, version)
    lines += [
        '    end',
        '  end',
        '',
        '  def install',
        '    bin.install "tlx"',
        '  end',
        '',
        '  test do',
        '    (testpath/"Spec.tla").write <<~TLA',
    ]
    lines += [f'      {line}' if line else '' for line in TEST_SPEC.splitlines()]
    lines += [
        '    TLA',
        '    (testpath/"Spec.cfg").write <<~CFG',
    ]
    lines += [f'      {line}' if line else '' for line in TEST_CFG.splitlines()]
    lines += [
        '    CFG',
        f'    assert_match "{SUCCESS_LINE}",',
        '                 shell_output("#{bin}/tlx check Spec.tla")',
        '  end',
        'end',
        '',
    ]
    return '\n'.join(lines)


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)

    try:
        version = normalize_version(args.version)
        if REPO_RE.match(args.repo) is None:
            raise ValueError(f'invalid --repo {args.repo!r} (expected OWNER/REPO)')
        sums = Path(args.sha256sums).read_text(encoding='utf-8')
        digests = parse_sha256sums(sums, version)
    except (OSError, ValueError) as error:
        print(f'{Path(__file__).name}: error: {error}', file=sys.stderr)
        return 2

    rendered = render_formula(version, args.repo, digests).encode('utf-8')
    output = Path(args.output)

    if args.check:
        try:
            current = output.read_bytes()
        except OSError as error:
            print(f'{Path(__file__).name}: error: {error}', file=sys.stderr)
            return 1
        if current != rendered:
            print(f'{Path(__file__).name}: error: {output} is out of date; '
                  'regenerate it with the same --version and --sha256sums', file=sys.stderr)
            return 1
        return 0

    try:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(rendered)
    except OSError as error:
        print(f'{Path(__file__).name}: error: {error}', file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
