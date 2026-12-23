#!/usr/bin/env python3
"""No internal task IDs (CMP-68, RT-49, SEM-40, ...) in tracked source, scripts,
docs and test data: they refer to a private backlog that readers of the
repository cannot see. Say what the ID stood for instead. File and function
names that embed an ID (tests/specs/CMP75Slide.tla, `cmp82_*`) don't match
(no hyphen) and are fine.

usage: python3 scripts/tests/test_no_task_ids.py [-v]
"""
import os, subprocess, sys, unittest
import testkit

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tlxlib import ROOT

# The pattern this guard refuses is the private-identifier policy of the tracked
# artifacts, and it has a second consumer in production: a history file's commit
# subjects are redacted with it before they are written
# (`bench_suite.commit_range`). The policy lives in production code and is read
# from there, so the guard and the redaction cannot drift apart (HARNESS-03: a
# test module is not a library; the direction of this import is the one the
# standard allows). The guard keeps its scope, its self-exemption and its
# good/bad fixtures of its own.
from benchmarking import policy
from benchmarking.policy import TASK_ID

SCOPE = ["crates", "scripts", "docs", "tests", "bench", ".agents", "README.md", "CONTRIBUTING.md", "AGENTS.md"]
SELF = "scripts/tests/test_no_task_ids.py"


def findings(name, text):
    return ["%s:%d: %s" % (name, n, m.group(0))
            for n, line in enumerate(text.splitlines(), 1) for m in TASK_ID.finditer(line)]


def tracked_files():
    try:
        out = subprocess.run(["git", "ls-files", "-z", "--"] + SCOPE, cwd=ROOT, check=True,
                             capture_output=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    return [p for p in out.decode("utf-8", "replace").split("\0") if p]


class NoTaskIds(unittest.TestCase):
    def test_pattern(self):
        bad = ["// (CMP-68: slower)", "RT-49", "see SEM-40 P2", "# LV-27(b)", "ENG-33."]
        good = ["CMP75Slide.tla", "cmp82_fold", "ABC-12", "SHA-256", "UTF-8", "AR-", "TLS-1"]
        for s in bad:
            self.assertTrue(findings("x", s), s)
        for s in good:
            self.assertEqual(findings("x", s), [], s)

    def test_tracked_files_have_no_task_ids(self):
        files = tracked_files()
        if files is None:
            self.skipTest("not a git checkout")
        found = []
        for name in files:
            path = os.path.join(ROOT, name)
            if name == SELF or not os.path.isfile(path):
                continue
            try:
                with open(path, encoding="utf-8") as f:
                    text = f.read()
            except (UnicodeDecodeError, OSError):
                continue
            found += findings(name, text)
        self.assertEqual(found, [], "internal task IDs in tracked files (describe what they stood for "
                                    "instead):\n" + "\n".join(found))


PREFIX = "CMP"


class PrivateIdentifierPolicy(testkit.GuardedTestCase):
    def test_a_task_id_is_redacted_and_the_rest_of_the_line_survives(self):
        for text in [f"Merge {PREFIX}-122: default tier", "RT" + "-49", "see SEM" + "-40 P2",
                     "# LV" + "-27(b)", "ENG" + "-33."]:
            with self.subTest(text=text):
                redacted = policy.redact(text)
                self.assertEqual(policy.TASK_ID.findall(redacted), [], redacted)
                self.assertEqual(redacted, policy.TASK_ID.sub("<task>", text))
                self.assertNotEqual(redacted, text)
        self.assertEqual(policy.redact(f"Merge {PREFIX}-122: default tier"), "Merge <task>: default tier")

    def test_an_identifier_that_is_not_a_task_id_is_untouched(self):
        for text in ["CMP75Slide.tla", "cmp82_fold", "ABC-12", "SHA-256", "UTF-8", "AR-", f"{PREFIX}-",
                     f"{PREFIX}75Slide", f"x{PREFIX}-1"]:
            with self.subTest(text=text):
                self.assertEqual(policy.redact(text), text)

    def test_the_guard_and_production_read_one_policy(self):
        self.assertIs(TASK_ID, policy.TASK_ID)
        self.assertEqual(policy.REDACTED, "<task>")

if __name__ == "__main__":
    unittest.main()
