"""The benchmark policies the passes used to copy have one owner.

`HARNESS-01`/`HARNESS-03`: revision matching, evidence ranking, the `bench`
import direction and the `target/bench` receipt selection are each defined once,
so a reader (and the next pass) cannot act on a second, drifted copy. These are
the unit checks; the passes' own behavior through each owner is covered by
`test_bench_suite.py`, `test_release_bench.py` and `test_speedup_audit.py`.
"""
import ast
import json
import os
import tempfile
import unittest
from unittest import mock

import check_imports
from benchmarking import cohorts, records, release, speedup_audit, suite
from benchmarking.records import evidence, load_records, normalize, record_path, write_records
from cloud import receipt as cloud_receipt


class RevisionMatching(unittest.TestCase):
    """One `records.same_revision`; `-dirty` never blurs into a clean commit."""

    def test_a_prefix_shorter_than_seven_characters_is_not_a_revision(self):
        self.assertFalse(records.same_revision("abc123", "abc1234"))
        self.assertFalse(records.same_revision("abc1234", "abc123"))
        self.assertTrue(records.same_revision("abc1234", "abc1234f00"))

    def test_a_dirty_tree_matches_only_itself(self):
        self.assertTrue(records.same_revision("abc1234-dirty", "abc1234-dirty"))
        self.assertFalse(records.same_revision("abc1234-dirty", "abc1234"))
        self.assertFalse(records.same_revision("abc1234", "abc1234-dirty"))

    def test_only_a_base_commit_comparison_strips_dirty(self):
        self.assertTrue(records.same_revision("abc1234-dirty", "abc1234", base_commit=True))
        # Stripping does not relax the prefix bound the canonical rule sets.
        self.assertFalse(records.same_revision("abc-dirty", "abc1234", base_commit=True))

    def test_every_reader_uses_the_one_rule(self):
        # (The imports are the assertion: a module that re-defines the rule
        # fails here, and `cloud_receipt.same_rev` is a thin base-commit call.)
        self.assertIs(suite.same_revision, records.same_revision)
        self.assertIs(release.same_revision, records.same_revision)
        # A cloud receipt is an identity check, not a base-commit comparison:
        # a dirty receipt never authorizes a clean launch or a clean binary pin.
        self.assertFalse(cloud_receipt.same_rev("abc1234-dirty", "abc1234"))
        self.assertTrue(cloud_receipt.same_rev("abc1234-dirty", "abc1234-dirty"))
        self.assertFalse(cloud_receipt.same_rev("abc", "abc1234"))
        self.assertFalse(cloud_receipt.same_rev("abc1234-dirty", "def5678"))


class EvidenceOrder(unittest.TestCase):
    """One tier order for a measured run, whether stored or kept in a history."""

    def test_a_completed_run_beats_a_later_timeout(self):
        self.assertGreater(records.evidence_of("success", 1.0, "2026-01-01"),
                           records.evidence_of("timeout", 9.0, "2026-01-02"))

    def test_the_longer_timeout_bound_proves_more(self):
        self.assertGreater(records.evidence_of("timeout", 20.0, "2026-01-01"),
                           records.evidence_of("timeout", 10.0, "2026-01-02"))

    def test_a_count_problem_proves_only_its_date(self):
        self.assertEqual(records.evidence_of("success", 5.0, "d", count_problems=True)[0], 0)

    def test_a_store_row_is_the_same_order(self):
        row = {"counts": {"result": "success"}, "metrics": {"wall_s": 2.0}, "date": "d",
               "provenance": {"count_problems": ["distinct 5 -> 6"]}}
        self.assertEqual(records.evidence(row),
                         records.evidence_of("success", 2.0, "d", count_problems=True))

    def test_an_unmeasured_completed_row_does_not_enter_the_completed_tier(self):
        # A missing wall is no timing; a measured zero still is one.
        self.assertEqual(records.evidence_of("success", None, "d")[0], 0)
        self.assertEqual(records.evidence_of("success", 0.0, "d")[0], 2)

    def test_an_unmeasured_row_never_replaces_a_published_timing(self):
        # `write_records` publishes one row per key through `record_of_record`,
        # so an unmeasured later success must not beat the measured row.
        def row(commit, date, walls):
            raw = {"model": "M", "mode": "-compile", "workers": 1, "walls": walls,
                   "cpu": [1.0] * len(walls), "result": "success", "distinct": 10,
                   "generated": 20, "depth": 3, "content_digest": "d" * 64,
                   "tlc_version": "v1", "compatibility": True}
            r = normalize({"commit": commit, "date": date,
                           "machine": "x86_64, tencent SA5.4XLARGE32"},
                          raw, "bench/history/a.json", "/runs/M")
            r["instance"] = {"type": "SA5.4XLARGE32", "arch": "x86_64", "description": "x86_64"}
            r["content_digest"], r["tlc_version"] = raw["content_digest"], raw["tlc_version"]
            return r

        measured = row("abc1234", "2026-01-01", [0.164])
        unmeasured = row("abc1234", "2026-02-01", [])
        self.assertEqual(record_path(measured), record_path(unmeasured))
        with tempfile.TemporaryDirectory() as root:
            write_records([measured, unmeasured], root)
            stored, = load_records(root)
        self.assertEqual(stored["metrics"]["wall_s"], 0.164)
        self.assertEqual(evidence(stored)[0], 2)


class ReceiptStrictness(unittest.TestCase):
    """A receipt authorizes only the exact clean revision and binary pins."""

    REV = "a" * 40
    BENCH = ["suite --sizes small"]

    def receipt(self, **over):
        r = {"rev": self.REV, "verify_exit": 0, "bench": self.BENCH, "bench_bins": []}
        r.update(over)
        return r

    def test_a_dirty_receipt_does_not_authorize_a_clean_launch(self):
        receipt = self.receipt(rev="a" * 7 + "-dirty")
        self.assertIsNotNone(cloud_receipt.receipt_problem(receipt, self.REV, (), 0, self.BENCH))
        self.assertIsNone(cloud_receipt.receipt_problem(receipt, "a" * 7 + "-dirty", (), 0, self.BENCH))

    def test_a_dirty_binary_revision_does_not_match_a_clean_pin(self):
        receipt = self.receipt(bench_bins=[{"name": "rel", "rev": "b" * 7 + "-dirty", "features": ""}])
        problem = cloud_receipt.receipt_problem(receipt, self.REV, [("rel", "b" * 7, "")], 0, self.BENCH)
        self.assertIn("rel@", problem)


class PublishedRows(unittest.TestCase):
    """The report's eligible latest-row selection and flagship cohort are shared."""

    def test_the_speedup_audit_selects_through_the_report_rule(self):
        with mock.patch.object(cohorts, "latest_rows", return_value=["rows"]) as latest:
            self.assertEqual(speedup_audit.selection(["a", "b"]), ["rows"])
        latest.assert_called_once_with(["a", "b"])

    def test_the_release_report_uses_the_reports_flagship_cohort(self):
        self.assertIs(release.flagship, cohorts.flagship)


class ReceiptExclusion(unittest.TestCase):
    """`select_bench_receipt(exclude=...)` ignores an earlier invocation's receipt."""

    REV = "a" * 40

    def receipt(self, rev=None):
        return {"rev": rev or self.REV, "verify_exit": 0, "bench": ["suite --sizes small"],
                "bench_bins": []}

    def result_dir(self, root, name, receipt=None):
        directory = os.path.join(root, name)
        os.makedirs(directory)
        with open(os.path.join(directory, "cloud.json"), "w") as stream:
            json.dump(receipt or self.receipt(), stream)
        return directory

    def test_a_stale_receipt_before_the_launch_does_not_authorize_it(self):
        with tempfile.TemporaryDirectory() as root:
            stale = self.result_dir(root, "run-old")
            current = self.result_dir(root, "run-new")
            path, _, problem = cloud_receipt.select_bench_receipt(
                root, self.REV, bench=["suite --sizes small"], exclude={os.path.basename(stale)})
            self.assertIsNone(problem)
            self.assertEqual(path, current)

    def test_excluding_everything_authorizes_nothing(self):
        with tempfile.TemporaryDirectory() as root:
            self.result_dir(root, "run-old")
            _, _, problem = cloud_receipt.select_bench_receipt(
                root, self.REV, bench=["suite --sizes small"], exclude={"run-old"})
            self.assertIsNotNone(problem)


class ImportDirection(unittest.TestCase):
    """No production module imports the `bench.py` entry point back.

    The shared runner is `benchmarking/runner.py`; a back-edge into the entry
    point would be the duplicate module identity and cycle `HARNESS-03` names,
    which is why the `bench` cluster of `ACCEPTED_CYCLES` is gone.
    """

    def test_the_entrypoint_is_not_a_library(self):
        offenders = []
        for path in sorted((records.ROOT / "scripts").rglob("*.py")):
            if "tests" in path.parts or path.name.startswith("test_") or path.name == "bench.py":
                continue
            for node in ast.walk(ast.parse(path.read_text())):
                if isinstance(node, ast.Import) and any(a.name == "bench" for a in node.names):
                    offenders.append(f"{path}:{node.lineno}")
                elif isinstance(node, ast.ImportFrom) and not node.level and node.module == "bench":
                    offenders.append(f"{path}:{node.lineno}")
        self.assertEqual(offenders, [])

    def test_the_bench_cycle_is_not_declared_any_more(self):
        self.assertNotIn("bench", {cycle["owner"] for cycle in check_imports.ACCEPTED_CYCLES})


if __name__ == "__main__":
    unittest.main()
