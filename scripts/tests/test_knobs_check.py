"""knobs_check.py: comment-blind Rust scan and stale-allowlist refusal."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import knobs_check  # noqa: E402

REGISTERED = "TLX_" + "REGISTERED"
FAKE_COMMENT = "TLX_" + "FAKE_COMMENT"
FAKE_LIT = "TLX_" + "FAKE_LIT"
FAKE_BLOCK = "TLX_" + "FAKE_BLOCK"
STALE_SYMBOL = "TLX_" + "STALE_SYMBOL"
ONLY_COMMENT = "TLX_" + "ONLY_COMMENT"
TEST_LITERAL = "TLX_" + "TEST_LITERAL"


def synthetic(files):
    """Run knobs_check.check over a synthetic file map via a git ls-files double."""
    listing = b"\0".join(name.encode() for name in files) + b"\0"
    with tempfile.TemporaryDirectory(prefix="tlx-knobs-test-") as tmp:
        root = Path(tmp)
        for name, text in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        with mock.patch.object(knobs_check, "run_git", return_value=mock.Mock(stdout=listing)):
            return knobs_check.check(root)


BASE = {
    "crates/tlx-base/src/knobs.rs": f'flag("{REGISTERED}")\n',
    "scripts/knobs_allowlist.json": "{}\n",
}


class KnobsCheck(unittest.TestCase):
    def test_rust_comments_are_ignored_but_string_literals_are_refused(self):
        files = dict(BASE, **{"crates/tlx-cli/src/lib.rs": f"// {FAKE_COMMENT}\n"})
        self.assertEqual(synthetic(files), [])
        files["crates/tlx-cli/src/lib.rs"] = f'const S: &str = "{FAKE_LIT}";\n'
        problems = synthetic(files)
        self.assertEqual(len(problems), 1, problems)
        self.assertIn(f"crates/tlx-cli/src/lib.rs:1: {FAKE_LIT}", problems[0])

    def test_block_comments_are_ignored(self):
        files = dict(BASE, **{"crates/tlx-cli/src/lib.rs":
                              f"/* {FAKE_BLOCK} */\nfn f() {{}}\n"})
        self.assertEqual(synthetic(files), [])

    def test_stale_allowlist_entry_is_refused_and_removed_entry_passes(self):
        files = dict(BASE, **{
            "scripts/knobs_allowlist.json": json.dumps(
                {"_symbols": {STALE_SYMBOL: "no longer present"}}),
        })
        problems = synthetic(files)
        self.assertTrue(any(f"stale _symbols entry {STALE_SYMBOL}" in p for p in problems),
                        problems)
        files["scripts/knobs_allowlist.json"] = "{}\n"
        self.assertEqual(synthetic(files), [])

    def test_stale_file_entry_is_detected_after_comment_stripping(self):
        files = dict(BASE, **{
            "crates/tlx-cli/src/lib.rs": f"// {ONLY_COMMENT}\n",
            "scripts/knobs_allowlist.json": json.dumps(
                {"crates/tlx-cli/src/lib.rs": {ONLY_COMMENT: "was a code mention"}}),
        })
        problems = synthetic(files)
        self.assertTrue(any(f"stale entry crates/tlx-cli/src/lib.rs: {ONLY_COMMENT}" in p
                            for p in problems), problems)
        files["crates/tlx-cli/src/lib.rs"] = f'const S: &str = "{ONLY_COMMENT}";\n'
        self.assertEqual(synthetic(files), [])

    def test_allowlisted_literal_is_accepted_and_unlisted_literal_refused(self):
        files = dict(BASE, **{
            "crates/tlx-cli/src/lib.rs": f'const S: &str = "{TEST_LITERAL}";\n',
            "scripts/knobs_allowlist.json": json.dumps(
                {"_symbols": {TEST_LITERAL: "negative-test literal"}}),
        })
        self.assertEqual(synthetic(files), [])
        files["scripts/knobs_allowlist.json"] = "{}\n"
        problems = synthetic(files)
        self.assertTrue(any(f"{TEST_LITERAL} is not registered" in p for p in problems), problems)


if __name__ == "__main__":
    unittest.main()
