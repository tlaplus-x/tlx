"""Validate the root composite action and run its shell block end to end.

The action delegates archive download, platform detection and SHA256SUMS
verification to `scripts/install.sh` (HARNESS-01). This module proves the
published contract: the YAML shape and outputs, that no `${{ inputs.* }}` or
`${{ github.* }}` expression is interpolated into the `run:` block, and that the
extracted bash block installs from a local release server for a pinned ref, the
latest release and the default directory, and refuses a tampered checksum without
writing `GITHUB_PATH` / `GITHUB_OUTPUT` (HARNESS-10, HARNESS-11).

`scripts/install.sh` is the single installer, so its suite owns the release
fixture: the synthetic archives, the local mirror, the platform shims and the
`SHA256SUMS` / latest-release routes come from `tests/test_install_script.py`
instead of a second copy that a release-layout change would have to update in
step. Only the action setup and the action assertions live here.

PyYAML is not a CI dependency (see `.github/requirements-ci.txt`), so the small
YAML subset parser below uses the standard library only.
"""

import os
import re
from pathlib import Path
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tests import test_install_script as installer

ROOT = Path(__file__).resolve().parents[2]
ACTION = ROOT / 'action.yml'

#: The release the installer suite's mirror publishes, and its stub binary.
VERSION = installer.VERSION
TAG = installer.TAG
REPO = installer.REPO
STUB = installer.STUB

#: The platform the installer suite's shims report; the action must not map one.
TARGET = 'x86_64-unknown-linux-gnu'

#: An expression that would let a workflow input reach the shell as code.
INTERPOLATION = r'\$\{\{\s*(?:inputs|github)\.'


# -- YAML subset -------------------------------------------------------------

class YamlError(ValueError):
    """The document is outside the subset this module needs to read."""


def _indent(line):
    return len(line) - len(line.lstrip(' '))


def _unquote(value):
    if len(value) >= 2 and value[0] == value[-1] and value[0] in '"\'':
        return value[1:-1]
    return value


def _is_structure(line):
    """Whether `line` takes part in the document's block structure."""
    stripped = line.strip()
    return bool(stripped) and not stripped.startswith('#')


def _next_structure(lines, index):
    """Advance past the blank lines and whole-line comments between block nodes."""
    while index < len(lines) and not _is_structure(lines[index][1]):
        index += 1
    return index


def _block_scalar(lines, index, parent_indent):
    """The literal lines of a block scalar, blank and `#` lines included.

    GitHub evaluates `${{ ... }}` expressions on every line of the scalar and
    Bash receives all of them, so the script a check reads must keep the lines a
    comment filter would take for document structure.
    """
    body = []
    while index < len(lines):
        raw = lines[index][1]
        if raw.strip() and _indent(raw) <= parent_indent:
            break
        body.append(raw)
        index += 1
    # Clip chomping: the trailing blank lines end the scalar, they are not content.
    while body and not body[-1].strip():
        body.pop()
    if not body:
        return [], index
    body_indent = min(_indent(raw) for raw in body if raw.strip())
    return [raw[body_indent:] for raw in body], index


def parse_yaml_subset(text):
    """Parse the mappings, sequences and block scalars of `action.yml`.

    Blank lines and comments between keys separate the document's nodes, but a
    block scalar keeps every line it spans (see `_block_scalar`).
    """
    lines = list(enumerate(text.splitlines(), 1))
    index = _next_structure(lines, 0)
    if index == len(lines):
        raise YamlError('empty document')
    value, index = _node(lines, index, 0)
    index = _next_structure(lines, index)
    if index != len(lines):
        raise YamlError(f'line {lines[index][0]}: trailing content')
    return value


def _node(lines, index, indent):
    if lines[index][1].lstrip().startswith('-'):
        return _sequence(lines, index, indent)
    return _mapping(lines, index, indent)


def _mapping(lines, index, indent):
    result = {}
    while True:
        index = _next_structure(lines, index)
        if index >= len(lines):
            break
        number, line = lines[index]
        current = _indent(line)
        text = line.strip()
        if current < indent or text.startswith('-'):
            break
        if current > indent:
            raise YamlError(f'line {number}: unexpected indentation')
        key, separator, value = text.partition(':')
        if not separator or not key.strip():
            raise YamlError(f'line {number}: expected "key: value"')
        key = key.strip()
        value = value.strip()
        index += 1
        if value in ('|', '|-', '|+', '>', '>-', '>+'):
            parts, index = _block_scalar(lines, index, current)
            result[key] = ' '.join(part.strip() for part in parts) if value[0] == '>' \
                else '\n'.join(parts)
        elif value:
            result[key] = _unquote(value)
        else:
            index = _next_structure(lines, index)
            if index < len(lines) and _indent(lines[index][1]) > current:
                result[key], index = _node(lines, index, _indent(lines[index][1]))
            else:
                result[key] = None
    return result, index


def _sequence(lines, index, indent):
    items = []
    while True:
        index = _next_structure(lines, index)
        if index >= len(lines):
            break
        number, line = lines[index]
        if _indent(line) != indent or not line.lstrip().startswith('-'):
            break
        rest = line.lstrip()[1:].strip()
        index += 1
        if not rest:
            index = _next_structure(lines, index)
            if index >= len(lines):
                raise YamlError(f'line {number}: sequence item has no body')
            item, index = _node(lines, index, indent + 2)
        else:
            key, separator, value = rest.partition(':')
            if not separator:
                raise YamlError(f'line {number}: expected a mapping item after "-"')
            item = {}
            value = value.strip()
            if value:
                item[key.strip()] = _unquote(value)
            else:
                index = _next_structure(lines, index)
                if index < len(lines) and _indent(lines[index][1]) > indent:
                    item[key.strip()], index = _node(lines, index, indent + 2)
                else:
                    item[key.strip()] = None
            index = _next_structure(lines, index)
            if index < len(lines) and _indent(lines[index][1]) > indent:
                rest_map, index = _mapping(lines, index, _indent(lines[index][1]))
                item.update(rest_map)
        items.append(item)
    return items, index


def run_values(node):
    """Every `run:` scalar of a parsed document, in document order."""
    if isinstance(node, dict):
        for key, value in node.items():
            if key == 'run' and isinstance(value, str):
                yield value
            else:
                yield from run_values(value)
    elif isinstance(node, list):
        for item in node:
            yield from run_values(item)


def interpolations(text):
    """The expression interpolations that could inject code into `text`."""
    return [match.group(0) for match in re.finditer(INTERPOLATION, text)]


def executable_lines(text):
    """`text` without the blank and whole-line comment lines Bash ignores."""
    return '\n'.join(line for line in text.splitlines()
                     if line.strip() and not line.lstrip().startswith('#'))


class ActionContract(unittest.TestCase):
    """The published YAML shape and the injection boundary of the action."""

    @classmethod
    def setUpClass(cls):
        cls.action = parse_yaml_subset(ACTION.read_text(encoding='utf-8'))
        cls.runs = list(run_values(cls.action))

    def test_metadata_inputs_and_outputs(self):
        self.assertEqual(self.action['name'], 'Setup tlx')
        self.assertEqual(
            self.action['description'],
            'Install a checksum-verified pre-built tlx TLA+ model checker binary and add it to PATH')

        inputs = self.action['inputs']
        self.assertEqual(inputs['version']['default'], 'auto')
        self.assertEqual(inputs['install-dir']['default'], '')
        self.assertIn(inputs['version']['required'], ('false', False))

        outputs = self.action['outputs']
        self.assertEqual(outputs['tlx-path']['value'], '${{ steps.install.outputs.tlx-path }}')
        self.assertEqual(outputs['version']['value'], '${{ steps.install.outputs.version }}')

    def test_single_composite_step_passes_inputs_through_env(self):
        runs = self.action['runs']
        self.assertEqual(runs['using'], 'composite')
        steps = runs['steps']
        self.assertEqual(len(steps), 1)
        step = steps[0]
        self.assertEqual(step['id'], 'install')
        self.assertEqual(step['shell'], 'bash')
        self.assertEqual(step['env']['INPUT_VERSION'], '${{ inputs.version }}')
        self.assertEqual(step['env']['INPUT_INSTALL_DIR'], '${{ inputs.install-dir }}')
        # The runner clears github.action_ref before the embedded shell step
        # runs, so the ref must be captured while this env mapping is evaluated.
        self.assertEqual(step['env']['ACTION_REF'], '${{ github.action_ref }}')
        self.assertNotIn('${{ inputs.', step['run'])
        self.assertNotIn('${{ github.', step['run'])

    def test_run_block_has_no_input_or_github_interpolation(self):
        self.assertEqual(len(self.runs), 1)
        self.assertEqual(interpolations(self.runs[0]), [])

    def test_run_block_preserves_the_whole_shell_scalar(self):
        # The interpolation scan and the end-to-end run must see exactly what
        # GitHub hands to Bash: every blank line and every comment line of the
        # scalar, which GitHub evaluates like any other.
        lines = ACTION.read_text(encoding='utf-8').splitlines()
        start = next(index for index, line in enumerate(lines)
                     if line.strip() == 'run: |') + 1
        key_indent = _indent(lines[start - 1])
        end = start
        while end < len(lines) and (
                not lines[end].strip() or _indent(lines[end]) > key_indent):
            end += 1
        body_indent = _indent(lines[start])
        expected = [line[body_indent:] for line in lines[start:end]]
        while expected and not expected[-1].strip():
            expected.pop()

        self.assertEqual(self.runs[0], '\n'.join(expected))
        self.assertIn('', self.runs[0].splitlines())
        self.assertTrue(any(line.lstrip().startswith('#')
                            for line in self.runs[0].splitlines()))

    def test_validator_rejects_interpolation_and_accepts_the_repaired_block(self):
        # A known-bad control for the check above (HARNESS-11): the same shape
        # with an input spliced into the shell must be refused, and the repaired
        # version accepted.
        bad = (
            'runs:\n'
            '  using: "composite"\n'
            '  steps:\n'
            '    - shell: bash\n'
            '      run: |\n'
            "        version='${{ inputs.version }}'\n"
        )
        repaired = bad.replace("'${{ inputs.version }}'", '"$INPUT_VERSION"')
        self.assertEqual(interpolations(next(run_values(parse_yaml_subset(bad)))), ['${{ inputs.'])
        self.assertEqual(interpolations(next(run_values(parse_yaml_subset(repaired)))), [])
        bad_github = bad.replace('inputs.version', 'github.ref_name')
        self.assertEqual(interpolations(next(run_values(parse_yaml_subset(bad_github)))),
                         ['${{ github.'])
        # A comment line is scanned too: GitHub expands it even though Bash
        # ignores it, so trimming it would hide an injection from the guard.
        commented = (
            'runs:\n'
            '  using: "composite"\n'
            '  steps:\n'
            '    - shell: bash\n'
            '      run: |\n'
            '        version=auto\n'
            '        # installs ${{ inputs.version }}\n'
        )
        text = next(run_values(parse_yaml_subset(commented)))
        self.assertIn('# installs', text)
        self.assertEqual(interpolations(text), ['${{ inputs.'])
        self.assertEqual(
            interpolations(next(run_values(parse_yaml_subset(
                commented.replace('${{ inputs.version }}', '$INPUT_VERSION'))))), [])

    def test_install_policy_is_delegated_to_the_installer(self):
        run = self.runs[0]
        self.assertIn('"$GITHUB_ACTION_PATH/scripts/install.sh"', run)
        # Delegation, not a second installer: the block never maps a platform,
        # builds a release URL or verifies a digest itself (HARNESS-01). The
        # scalar's comments describe that contract in prose, so only the lines
        # Bash executes are checked for a duplicated implementation.
        code = executable_lines(run)
        for duplicated in ('sha256sum', 'shasum', 'curl ', 'tar ', 'uname', 'SHA256SUMS'):
            self.assertNotIn(duplicated, code)
        self.assertIn('"$GITHUB_PATH"', code)
        self.assertIn('"$GITHUB_OUTPUT"', code)
        self.assertIn('INSTALL_BASE_URL', code)
        self.assertIn('ACTION_REF', code)


class ReleaseFixture:
    """The installer suite's release mirror, platform shims and observations.

    `scripts/install.sh` is the single installer (HARNESS-01), so its suite owns
    the fixture that synthesizes a release; these are that suite's own methods,
    reused instead of copied. No `test_*` method is taken, so unittest discovery
    never collects the installer cases a second time here.
    """

    # The installer fixture's own allocation of the temporary tree and log.
    setUp = installer.InstallerTests.setUp
    tearDown = installer.InstallerTests.tearDown
    _shim = installer.InstallerTests._shim
    install_shims = installer.InstallerTests.install_shims
    serve_release = installer.InstallerTests.serve_release
    env = installer.InstallerTests.env
    requests = installer.InstallerTests.requests
    invocations = installer.InstallerTests.invocations
    # Rebind the descriptor so `cls` is this suite's case, not the installer's.
    setUpClass = classmethod(installer.InstallerTests.setUpClass.__func__)
    tearDownClass = classmethod(installer.InstallerTests.tearDownClass.__func__)


class CompositeActionRun(ReleaseFixture, unittest.TestCase):
    """The extracted `run:` block against the installer suite's release mirror."""

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.run_block = next(
            run_values(parse_yaml_subset(ACTION.read_text(encoding='utf-8'))))

    def setUp(self):
        super().setUp()
        self.runner_temp = self.root / 'runner-temp'
        self.runner_temp.mkdir()
        self.github_path = self.root / 'github_path'
        self.github_path.write_text('', encoding='utf-8')
        self.github_output = self.root / 'github_output'
        self.github_output.write_text('', encoding='utf-8')
        self.script = self.root / 'run.sh'
        self.script.write_text(self.run_block + '\n', encoding='utf-8')

    # -- fixtures -----------------------------------------------------------

    def install_platform_shims(self):
        """Report Linux x86_64 with glibc, whatever the host runs."""
        self.install_shims('Linux', 'x86_64', ldd_output=installer.GLIBC)

    def env(self):
        env = super().env()
        env.update({
            'RUNNER_TEMP': str(self.runner_temp),
            'GITHUB_ACTION_PATH': str(ROOT),
            'GITHUB_PATH': str(self.github_path),
            'GITHUB_OUTPUT': str(self.github_output),
            'INSTALL_BASE_URL': self.base_url,
        })
        # The runner does not export the action ref to the embedded shell step;
        # the action reads it from the evaluated ACTION_REF mapping instead.
        env.pop('GITHUB_ACTION_REF', None)
        return env

    def run_action(self, cwd=ROOT, **overrides):
        env = self.env()
        env.update({key: str(value) for key, value in overrides.items()})
        return subprocess.run(
            ['bash', '--noprofile', '--norc', '-e', '-o', 'pipefail', str(self.script)],
            capture_output=True, text=True, env=env, cwd=cwd, timeout=180)

    def outputs(self):
        text = self.github_output.read_text(encoding='utf-8')
        return dict(line.split('=', 1) for line in text.splitlines() if '=' in line)

    # -- contract -----------------------------------------------------------

    def test_pinned_action_ref_installs_that_release(self):
        self.install_platform_shims()
        self.serve_release()

        done = self.run_action(
            ACTION_REF=TAG, INPUT_VERSION='auto', INPUT_INSTALL_DIR=str(self.install_dir))

        self.assertEqual(done.returncode, 0, done.stderr)
        installed = self.install_dir / 'tlx'
        self.assertEqual(installed.read_bytes(), STUB)
        self.assertTrue(os.access(installed, os.X_OK))
        self.assertEqual(self.github_path.read_text(encoding='utf-8').splitlines(),
                         [str(self.install_dir)])
        self.assertEqual(self.outputs(), {
            'tlx-path': str(installed),
            'version': VERSION,
        })
        self.assertIn(
            f'/{REPO}/releases/download/{TAG}/{installer.release_name(TARGET)}', self.requests())
        self.assertFalse(
            any(path.endswith('/releases/latest') for path in self.requests()),
            'a release-tag ref must not resolve the latest release')
        # The platform detection belongs to install.sh, not to the action.
        self.assertEqual(self.invocations(), [
            [str(self.bin / 'uname'), '-s'],
            [str(self.bin / 'uname'), '-m'],
            [str(self.bin / 'ldd'), '--version'],
        ])
        self.assertEqual(list(self.tmp.iterdir()), [], 'the staging directory is cleaned up')

    def test_main_ref_with_auto_resolves_the_latest_release(self):
        self.install_platform_shims()
        self.serve_release()

        done = self.run_action(
            ACTION_REF='main', INPUT_VERSION='auto', INPUT_INSTALL_DIR=str(self.install_dir))

        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn(f'/{REPO}/releases/latest', self.requests())
        self.assertIn(f'/{REPO}/releases/tag/{TAG}', self.requests())
        self.assertEqual(self.outputs()['version'], VERSION)
        self.assertEqual((self.install_dir / 'tlx').read_bytes(), STUB)

    def test_explicit_bare_version_skips_latest_resolution(self):
        self.install_platform_shims()
        self.serve_release()

        done = self.run_action(
            ACTION_REF='main', INPUT_VERSION=VERSION,
            INPUT_INSTALL_DIR=str(self.install_dir))

        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(self.outputs()['version'], VERSION)
        self.assertNotIn(f'/{REPO}/releases/latest', self.requests())
        self.assertIn(
            f'/{REPO}/releases/download/{TAG}/{installer.release_name(TARGET)}', self.requests())

    def test_empty_install_dir_uses_runner_temp(self):
        self.install_platform_shims()
        self.serve_release()

        done = self.run_action(
            ACTION_REF=TAG, INPUT_VERSION='auto', INPUT_INSTALL_DIR='')

        self.assertEqual(done.returncode, 0, done.stderr)
        expected = self.runner_temp / 'tlx-bin'
        self.assertEqual((expected / 'tlx').read_bytes(), STUB)
        self.assertEqual(self.outputs(), {
            'tlx-path': str(expected / 'tlx'),
            'version': VERSION,
        })

    def test_explicit_latest_overrides_a_release_tag_ref(self):
        self.install_platform_shims()
        self.serve_release()

        done = self.run_action(
            ACTION_REF=TAG, INPUT_VERSION='latest',
            INPUT_INSTALL_DIR=str(self.install_dir))

        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn(f'/{REPO}/releases/latest', self.requests())
        self.assertEqual(self.outputs()['version'], VERSION)

    def test_relative_install_dir_is_resolved_to_an_absolute_path(self):
        self.install_platform_shims()
        self.serve_release()

        done = self.run_action(
            cwd=self.root, ACTION_REF=TAG, INPUT_VERSION='auto',
            INPUT_INSTALL_DIR='local-bin')

        self.assertEqual(done.returncode, 0, done.stderr)
        installed = self.root / 'local-bin'
        self.assertEqual(self.outputs(), {
            'tlx-path': str(installed / 'tlx'),
            'version': VERSION,
        })
        self.assertEqual(self.github_path.read_text(encoding='utf-8').splitlines(),
                         [str(installed)])

    def test_multiline_install_dir_is_refused_before_installing(self):
        self.install_platform_shims()
        self.serve_release()

        for label, value in (('LF', 'line\nbreak'), ('CR', 'line\rbreak')):
            with self.subTest(case=label):
                done = self.run_action(
                    ACTION_REF=TAG, INPUT_VERSION='auto', INPUT_INSTALL_DIR=value)

                self.assertNotEqual(done.returncode, 0)
                self.assertIn('line break', done.stderr)
                self.assertEqual(self.github_path.read_text(encoding='utf-8'), '')
                self.assertEqual(self.github_output.read_text(encoding='utf-8'), '')
                self.assertEqual(self.requests(), [],
                                 'the directory is checked before any download')

    def test_tampered_checksums_leave_outputs_unwritten(self):
        self.install_platform_shims()
        wrong = '0' * 64  # a well-formed digest no published archive can match
        self.serve_release(sums_text=f'{wrong}  {installer.release_name(TARGET)}\n')

        done = self.run_action(
            ACTION_REF=TAG, INPUT_VERSION='auto', INPUT_INSTALL_DIR=str(self.install_dir))

        self.assertNotEqual(done.returncode, 0)
        self.assertIn('checksum mismatch', done.stderr)
        self.assertEqual(self.github_path.read_text(encoding='utf-8'), '')
        self.assertEqual(self.github_output.read_text(encoding='utf-8'), '')
        self.assertFalse((self.install_dir / 'tlx').exists())


if __name__ == '__main__':
    unittest.main()
