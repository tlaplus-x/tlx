"""Unit and workflow-wiring tests for `scripts/ci_scope.py` and `.github/workflows/ci.yml`."""
import re
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / "scripts"
WORKFLOW = ROOT / ".github/workflows/ci.yml"
sys.path.insert(0, str(SCRIPTS))

import ci_scope
import tempdirs
import verify


def split_workflow_jobs(text: str) -> dict[str, str]:
    """Slice a GitHub Actions workflow into per-job text blocks under `jobs:`."""
    match = re.search(r"^jobs:\n", text, re.M)
    if not match:
        raise AssertionError("workflow has no jobs: section")
    body = text[match.end():]
    headers = list(re.finditer(r"^  ([a-z0-9_-]+):\n", body, re.M))
    jobs = {}
    for index, header in enumerate(headers):
        end = headers[index + 1].start() if index + 1 < len(headers) else len(body)
        jobs[header.group(1)] = body[header.start():end]
    return jobs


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
            "scripts/cloud/cloud_common.py",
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
            "scripts/modelcheck/results.py",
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
        # Living guard: if scripts/spectest.py gains a new local dependency,
        # ci_scope must include it so conformance CI cannot miss changes to it.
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

            # Docs-only branch skips heavy jobs.
            self._git(repo, "checkout", "-b", "docs-only")
            (repo / "docs/notes.md").write_text("# Updated notes\n", encoding="utf-8")  # doccheck: ignore
            self._git(repo, "commit", "-am", "docs update")
            scope, _ = ci_scope.decide_scope("pull_request", base_sha, cwd=repo)
            self.assertFalse(scope["rust_test"])
            self.assertFalse(scope["spectest"])
            self.assertFalse(scope["lean"])
            self.assertTrue(scope["doc_examples"])

            # Renaming a Rust file into docs/ must still trigger full Rust CI (--no-renames).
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
        jobs = split_workflow_jobs(text)
        self.assertEqual(
            set(jobs),
            {"changes", "quality", "lean", "rust-test", "spectest", "ci"},
        )

        # `changes` exports every key from SCOPE_KEYS and runs ci_scope.py.
        changes = jobs["changes"]
        self.assertIn("python3 scripts/ci_scope.py", changes)
        for key in ci_scope.SCOPE_KEYS:
            self.assertIn(f"{key}: ${{{{ steps.scope.outputs.{key} }}}}", changes)

        # Heavy jobs depend on `changes` and gate on their matching flag.
        for job_name, key in (("lean", "lean"), ("rust-test", "rust_test"), ("spectest", "spectest")):
            block = jobs[job_name]
            self.assertIn("needs: [changes]", block)
            self.assertIn(f"if: needs.changes.outputs.{key} == 'true'", block)

        # `quality` depends on `changes` and gates Rust steps + doccheck --require-examples.
        quality = jobs["quality"]
        self.assertIn("needs: [changes]", quality)
        self.assertIn("if: needs.changes.outputs.rust_fmt == 'true'", quality)
        self.assertIn("if: needs.changes.outputs.rust_clippy == 'true'", quality)
        self.assertIn("if: needs.changes.outputs.doc_examples == 'true'", quality)

        # Aggregator `ci` requires `changes` + `quality` and validates every gated job against its flag.
        ci_job = jobs["ci"]
        self.assertIn("needs: [changes, quality, lean, rust-test, spectest]", ci_job)
        self.assertIn('test "$CHANGES_RESULT" = success', ci_job)
        self.assertIn('test "$QUALITY_RESULT" = success', ci_job)
        self.assertIn('check_job lean "$RUN_LEAN" "$LEAN_RESULT"', ci_job)
        self.assertIn('check_job rust-test "$RUN_RUST_TEST" "$RUST_TEST_RESULT"', ci_job)
        self.assertIn('check_job spectest "$RUN_SPECTEST" "$SPECTEST_RESULT"', ci_job)


if __name__ == "__main__":
    unittest.main()
