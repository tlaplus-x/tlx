"""Unit and workflow-wiring tests for `scripts/ci_scope.py` and `.github/workflows/ci.yml`."""
import re
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / "scripts"
WORKFLOW = ROOT / ".github/workflows/ci.yml"
RETRY_WORKFLOW = ROOT / ".github/workflows/ci-retry.yml"
sys.path.insert(0, str(SCRIPTS))

import ci_scope
import tempdirs
import testkit
import verify


def workflow_steps(block: str) -> list[str]:
    """Split a job block into step-item texts at the six-space `- ` indent."""
    steps = []
    current = None
    for line in block.splitlines():
        if line.startswith("      - "):
            if current is not None:
                steps.append("\n".join(current))
            current = [line]
        elif current is not None and line.startswith("      #"):
            steps.append("\n".join(current))
            current = None
        elif current is not None:
            current.append(line)
    if current is not None:
        steps.append("\n".join(current))
    return steps


def anchored_steps(block: str) -> dict[str, str]:
    """Return `{anchor: step text}` for `- &anchor` mappings in a job block."""
    anchored = {}
    for step in workflow_steps(block):
        first = step.splitlines()[0]
        match = re.match(r"^      - &([A-Za-z0-9_-]+)\s*$", first)
        if match:
            anchored[match.group(1)] = step
    return anchored


def alias_steps(block: str) -> list[str]:
    """Return anchor names of `- *alias` items in a job block, in order."""
    aliases = []
    for step in workflow_steps(block):
        first = step.splitlines()[0]
        match = re.match(r"^      - \*([A-Za-z0-9_-]+)\s*$", first)
        if match:
            aliases.append(match.group(1))
    return aliases


def java_setup_problems(text: str, *, expected_steps: int) -> list[str]:
    """Report setup-java steps that do not use the Microsoft JDK 21 distribution."""
    jobs = testkit.split_workflow_jobs(text)
    steps = [
        step
        for block in jobs.values()
        for step in workflow_steps(block)
        if "uses: actions/setup-java@" in step
    ]
    problems = []
    if len(steps) != expected_steps:
        problems.append(f"expected {expected_steps} setup-java steps, found {len(steps)}")
    for step in steps:
        if "distribution: microsoft" not in step:
            problems.append(f"non-Microsoft Java distribution: {step.splitlines()[0]}")
        if 'java-version: "21"' not in step:
            problems.append(f"unexpected Java version: {step.splitlines()[0]}")
    return problems


def inline_run_scalar_problems(text: str) -> list[str]:
    """Report unquoted inline `run:` scalars YAML rejects for a `: ` sequence."""
    problems = []
    for number, line in enumerate(text.splitlines(), 1):
        match = re.match(r"^\s*(?:-\s+)?run:\s*(.*)$", line)
        if not match:
            continue
        value = match.group(1)
        if not value or value[0] in "|>'\"":
            continue
        if ": " in value:
            problems.append(f"line {number}: unquoted colon-space in run scalar")
    return problems


class ClassifyPathsTest(unittest.TestCase):
    def test_empty_paths_disables_heavy_jobs(self):
        self.assertEqual(ci_scope.classify_paths([]), ci_scope.all_disabled())

    def test_docs_only_enables_doc_examples_only(self):
        for path in (
            "docs/testing.md",
            "docs/design.md",
            "README.md",
            "CONTRIBUTING.md",
            "SECURITY.md",
            "bench/README.md",
            ".agents/skills/tlx-release-benchmark/SKILL.md",
        ):
            with self.subTest(path=path):
                scope = ci_scope.classify_paths([path])
                self.assertEqual(
                    scope,
                    {
                        "rust_fmt": False,
                        "rust_clippy": False,
                        "doc_examples": True,
                        "rust_test": False,
                        "spectest": False,
                        "lean": False,
                    },
                )

    def test_non_code_and_unrelated_scripts_skip_all_heavy_jobs(self):
        for path in (
            "AGENTS.md",
            "LICENSE",
            ".gitignore",
            "action.yml",
            "Formula/tlx.rb",
            ".github/labels.json",
            ".github/requirements-ci.txt",
            ".github/workflows/release.yml",
            ".github/workflows/release-benchmark.yml",
            ".github/workflows/sanitizers.yml",
            "docs/assets/performance.svg",
            "bench/repr-models.toml",
            "bench/history/sample.json",
            "corpus/external.json",
            "scripts/bench.py",
            "scripts/benchmarking/records.py",
            "scripts/install.sh",
            "scripts/tests/test_bench_cli.py",
        ):
            with self.subTest(path=path):
                self.assertEqual(ci_scope.classify_paths([path]), ci_scope.all_disabled())

    def test_rust_and_ci_meta_trigger_full_suite(self):
        for path in (
            "crates/tlx-eval/src/lib.rs",
            "crates/tlx-cli/tests/autosym.rs",
            "Cargo.toml",
            "Cargo.lock",
            "rust-toolchain.toml",
            ".github/workflows/ci.yml",
            "scripts/ci_scope.py",
        ):
            with self.subTest(path=path):
                self.assertEqual(ci_scope.classify_paths([path]), ci_scope.all_enabled())

    def test_rustfmt_config_triggers_rust_fmt_only(self):
        scope = ci_scope.classify_paths(["rustfmt.toml"])
        self.assertEqual(
            scope,
            {
                "rust_fmt": True,
                "rust_clippy": False,
                "doc_examples": False,
                "rust_test": False,
                "spectest": False,
                "lean": False,
            },
        )

    def test_proofs_trigger_lean_rust_test_and_clippy_only(self):
        for path in ("proofs/check_generated.py", "proofs/symmetry/Keyed.tla"):
            with self.subTest(path=path):
                scope = ci_scope.classify_paths([path])
                self.assertEqual(
                    scope,
                    {
                        "rust_fmt": False,
                        "rust_clippy": True,
                        "doc_examples": False,
                        "rust_test": True,
                        "spectest": False,
                        "lean": True,
                    },
                )

    def test_tests_dir_triggers_rust_test_spectest_and_clippy(self):
        for path in ("tests/specs/A1.tla", "tests/expected_failures.json"):
            with self.subTest(path=path):
                scope = ci_scope.classify_paths([path])
                self.assertEqual(
                    scope,
                    {
                        "rust_fmt": False,
                        "rust_clippy": True,
                        "doc_examples": False,
                        "rust_test": True,
                        "spectest": True,
                        "lean": False,
                    },
                )

    def test_spectest_harness_triggers_spectest_only(self):
        for path in (
            "scripts/spectest.py",
            "scripts/contract.py",
            "scripts/tlc.py",
            "scripts/tlxlib.py",
            "scripts/tracecheck.py",
            "scripts/tempdirs.py",
            "scripts/rust_lex.py",
            "scripts/modelcheck/manifest.py",
            "scripts/harness/process.py",
        ):
            with self.subTest(path=path):
                scope = ci_scope.classify_paths([path])
                self.assertEqual(
                    scope,
                    {
                        "rust_fmt": False,
                        "rust_clippy": False,
                        "doc_examples": False,
                        "rust_test": False,
                        "spectest": True,
                        "lean": False,
                    },
                )

    def test_fetch_deps_triggers_rust_test_and_spectest(self):
        for path in ("scripts/fetch-deps.sh", "scripts/dependencies.py"):
            with self.subTest(path=path):
                scope = ci_scope.classify_paths([path])
                self.assertEqual(
                    scope,
                    {
                        "rust_fmt": False,
                        "rust_clippy": False,
                        "doc_examples": False,
                        "rust_test": True,
                        "spectest": True,
                        "lean": False,
                    },
                )

    def test_doccheck_scripts_trigger_doc_examples_only(self):
        for path in ("scripts/doccheck.py", "scripts/doc_tla.py"):
            with self.subTest(path=path):
                scope = ci_scope.classify_paths([path])
                self.assertEqual(
                    scope,
                    {
                        "rust_fmt": False,
                        "rust_clippy": False,
                        "doc_examples": True,
                        "rust_test": False,
                        "spectest": False,
                        "lean": False,
                    },
                )

    def test_mixed_paths_union_scopes(self):
        scope = ci_scope.classify_paths(["./docs/testing.md", "scripts/spectest.py"])
        self.assertEqual(
            scope,
            {
                "rust_fmt": False,
                "rust_clippy": False,
                "doc_examples": True,
                "rust_test": False,
                "spectest": True,
                "lean": False,
            },
        )

    def test_spectest_transitive_imports_are_all_classified(self):
        deps = [Path(p).as_posix() for p in verify.overlay_files(SCRIPTS, ["spectest"])]
        self.assertIn("scripts/spectest.py", deps)
        for dep in deps:
            with self.subTest(dep=dep):
                self.assertTrue(
                    ci_scope.classify_paths([dep])["spectest"],
                    f"{dep} is transitively imported by scripts/spectest.py but does not trigger spectest",
                )


class DecideScopeAndGitTest(unittest.TestCase):
    def _git(self, repo: Path, *args: str) -> str:
        res = subprocess.run(
            ["git", *args],
            cwd=repo,
            capture_output=True,
            text=True,
            check=True,
        )
        return res.stdout.strip()

    def test_non_pr_events_always_run_full_ci(self):
        for event in ("push", "workflow_dispatch", "schedule", ""):
            with self.subTest(event=event):
                scope, _ = ci_scope.decide_scope(event, "")
                self.assertEqual(scope, ci_scope.all_enabled())

    def test_pull_request_missing_or_invalid_base_fails_closed(self):
        scope, reason = ci_scope.decide_scope("pull_request", "")
        self.assertEqual(scope, ci_scope.all_enabled())
        self.assertIn("fail-closed", reason)

        with tempdirs.TemporaryDirectory(prefix="tlx-ci-scope-") as tmp:
            scope2, reason2 = ci_scope.decide_scope("pull_request", "deadbeef", cwd=tmp)
            self.assertEqual(scope2, ci_scope.all_enabled())
            self.assertIn("fail-closed", reason2)

    def test_git_diff_catches_rename_out_of_crates_and_docs_only_pr(self):
        with tempdirs.TemporaryDirectory(prefix="tlx-ci-scope-") as tmp:
            repo = Path(tmp)
            self._git(repo, "init", "-b", "main")
            self._git(repo, "config", "user.name", "Test")
            self._git(repo, "config", "user.email", "test@example.com")

            (repo / "crates/demo/src").mkdir(parents=True)
            (repo / "crates/demo/src/lib.rs").write_text("pub fn demo() -> i32 { 1 }\n", encoding="utf-8")
            (repo / "docs").mkdir()
            (repo / "docs/notes.md").write_text("# Notes\n", encoding="utf-8")  # doccheck: ignore
            self._git(repo, "add", ".")
            self._git(repo, "commit", "-m", "initial")
            base_sha = self._git(repo, "rev-parse", "HEAD")

            self._git(repo, "checkout", "-b", "docs-only")
            (repo / "docs/notes.md").write_text("# Updated notes\n", encoding="utf-8")  # doccheck: ignore
            self._git(repo, "commit", "-am", "docs update")
            scope, _ = ci_scope.decide_scope("pull_request", base_sha, cwd=repo)
            self.assertFalse(scope["rust_test"])
            self.assertFalse(scope["spectest"])
            self.assertFalse(scope["lean"])
            self.assertTrue(scope["doc_examples"])

            self._git(repo, "checkout", "-b", "rename-out", base_sha)
            self._git(repo, "mv", "crates/demo/src/lib.rs", "docs/moved.md")  # doccheck: ignore
            self._git(repo, "commit", "-m", "move crate file out")
            rename_scope, _ = ci_scope.decide_scope("pull_request", base_sha, cwd=repo)
            self.assertEqual(rename_scope, ci_scope.all_enabled())

    def test_cli_writes_github_output(self):
        with tempdirs.TemporaryDirectory(prefix="tlx-ci-scope-") as tmp:
            out_file = Path(tmp) / "github_output.txt"
            rc = ci_scope.main(["--event", "push", "--github-output", str(out_file)])
            self.assertEqual(rc, 0)
            lines = out_file.read_text(encoding="utf-8").splitlines()
            self.assertEqual(lines, [f"{k}=true" for k in ci_scope.SCOPE_KEYS])


class WorkflowWiringTest(unittest.TestCase):
    def test_ci_workflow_wires_changes_gates_and_aggregator(self):
        text = WORKFLOW.read_text(encoding="utf-8")
        jobs = testkit.split_workflow_jobs(text)
        self.assertEqual(
            set(jobs),
            {"changes", "quality", "lean", "rust-test", "spectest", "macos", "ci"},
        )

        changes = jobs["changes"]
        self.assertIn("python3 scripts/ci_scope.py", changes)
        for key in ci_scope.SCOPE_KEYS:
            self.assertIn(f"{key}: ${{{{ steps.scope.outputs.{key} }}}}", changes)

        for job_name, key in (("lean", "lean"), ("rust-test", "rust_test"), ("spectest", "spectest")):
            block = jobs[job_name]
            self.assertIn("needs: [changes]", block)
            self.assertIn(f"if: needs.changes.outputs.{key} == 'true'", block)

        macos = jobs["macos"]
        self.assertIn("runs-on: macos-15", macos)
        self.assertIn("needs: [changes]", macos)
        self.assertIn(
            "if: needs.changes.outputs.rust_test == 'true' || needs.changes.outputs.spectest == 'true'",
            macos,
        )
        self.assertIn("cargo test --workspace --profile test-release --locked --no-fail-fast", macos)
        suites = (
            "spectest",
            "spectest-compile",
            "spectest-paranoid",
            "spectest-jit-paranoid",
            "spectest-c",
            "spectest-compile-w8",
            "spectest-default",
        )
        shared_steps = anchored_steps(jobs["spectest"])
        macos_aliases = alias_steps(macos)
        self.assertEqual(len(shared_steps), 7)
        self.assertEqual(len(macos_aliases), 7)
        self.assertEqual(len(set(macos_aliases)), 7)
        self.assertNotIn("--suite ", macos)
        for suite in suites:
            with self.subTest(suite=suite):
                self.assertEqual(text.count(f"--suite {suite} "), 1)
        aliased_suites = []
        for alias in macos_aliases:
            with self.subTest(alias=alias):
                self.assertIn(alias, shared_steps)
                definition = shared_steps[alias]
                self.assertIn("if: needs.changes.outputs.spectest == 'true'", definition)
                self.assertIn('-j "$CARGO_BUILD_JOBS"', definition)
                matches = [suite for suite in suites if f"--suite {suite} " in definition]
                self.assertEqual(len(matches), 1)
                aliased_suites.append(matches[0])
        self.assertEqual(aliased_suites, list(suites))
        self.assertNotIn("macos-15", jobs["rust-test"])
        self.assertNotIn("macos-15", jobs["spectest"])

        quality = jobs["quality"]
        self.assertIn("needs: [changes]", quality)
        self.assertIn("if: needs.changes.outputs.rust_fmt == 'true'", quality)
        self.assertIn("if: needs.changes.outputs.rust_clippy == 'true'", quality)
        self.assertIn("if: needs.changes.outputs.doc_examples == 'true'", quality)

        ci_job = jobs["ci"]
        self.assertIn("needs: [changes, quality, lean, rust-test, spectest, macos]", ci_job)
        self.assertIn('test "$CHANGES_RESULT" = success', ci_job)
        self.assertIn('test "$QUALITY_RESULT" = success', ci_job)
        self.assertIn('check_job lean "$RUN_LEAN" "$LEAN_RESULT"', ci_job)
        self.assertIn('check_job rust-test "$RUN_RUST_TEST" "$RUST_TEST_RESULT"', ci_job)
        self.assertIn('check_job spectest "$RUN_SPECTEST" "$SPECTEST_RESULT"', ci_job)
        self.assertIn('check_job macos "$RUN_MACOS" "$MACOS_RESULT"', ci_job)
        self.assertIn("contains(needs.*.result, 'failure')", ci_job)

    def test_ci_workflows_install_java_without_adoptium_api(self):
        for path, expected in (
            (WORKFLOW, 4),
            (ROOT / ".github/workflows/sanitizers.yml", 1),
        ):
            text = path.read_text(encoding="utf-8")
            self.assertEqual(java_setup_problems(text, expected_steps=expected), [], path.name)

    def test_java_setup_guard_rejects_temurin(self):
        text = WORKFLOW.read_text(encoding="utf-8")
        bad = text.replace("distribution: microsoft", "distribution: temurin", 1)
        self.assertNotEqual(bad, text)
        self.assertNotEqual(java_setup_problems(bad, expected_steps=4), [])
        repaired = bad.replace("distribution: temurin", "distribution: microsoft", 1)
        self.assertEqual(java_setup_problems(repaired, expected_steps=4), [])

    def test_workflow_inline_run_scalars_are_valid_yaml(self):
        for path in sorted((ROOT / ".github/workflows").glob("*.yml")):
            text = path.read_text(encoding="utf-8")
            self.assertEqual(inline_run_scalar_problems(text), [], path.name)

    def test_inline_run_scalar_guard_rejects_and_accepts_quoted_colon_space(self):
        bad = "        run: echo sanitizer_selftest:: -- --ignored\n"
        self.assertNotEqual(inline_run_scalar_problems(bad), [])
        repaired = '        run: "echo sanitizer_selftest:: -- --ignored"\n'
        self.assertEqual(inline_run_scalar_problems(repaired), [])

    def test_ci_retry_workflow_runs_trusted_policy_only(self):
        self.assertTrue(RETRY_WORKFLOW.is_file())
        text = RETRY_WORKFLOW.read_text(encoding="utf-8")
        self.assertIn("workflow_run:", text)
        self.assertIn('workflows: ["CI", "Sanitizers"]', text)
        self.assertIn("types: [completed]", text)
        self.assertIn("permissions:\n  actions: write\n  contents: read", text)
        self.assertIn(
            "github.event.workflow_run.conclusion == 'failure'",
            text,
        )
        self.assertIn(
            "github.event.workflow_run.conclusion == 'cancelled'",
            text,
        )
        self.assertIn(
            "actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1",
            text,
        )
        self.assertIn("persist-credentials: false", text)
        self.assertNotIn("head_sha", text)
        self.assertNotIn("head_repository", text)
        self.assertNotRegex(text, r"(?m)^\s+ref:")
        for name in ("REPO", "RUN_ID", "RUN_ATTEMPT", "CONCLUSION"):
            with self.subTest(env=name):
                self.assertIn(f"{name}: ${{{{ github.event.", text)
        self.assertIn("GITHUB_TOKEN: ${{ secrets.GITHUB_TOKEN }}", text)
        self.assertIn("python3 scripts/ci_retry.py", text)
        run_section = text.split("run: |", 1)[1]
        self.assertNotIn("${{", run_section)


if __name__ == "__main__":
    unittest.main()
