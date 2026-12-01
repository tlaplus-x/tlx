"""CODE-22 refusal/repair fixtures for the Rust test temp_dir scan.

Synthetic trees use ``tempdirs.TemporaryDirectory`` so the fixtures themselves
are attributable and cleaned on failure. The allowlist is always supplied by
the fixture; the repository's own list is only exercised by the real-tree test.
"""
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import tempdirs

ROOT = Path(__file__).resolve().parents[2]
TEST_TARGET = 'crates/foo/tests/bar.rs'
SRC_FILE = 'crates/foo/src/bar.rs'
CALL = 'fn caller() { let path = std::env::temp_dir().join("scratch"); }\n'


def write(root, rel, text):
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def problems(root, allowlist=()):
    return tempdirs.check_rust_test_tempdirs(root, allowlist=allowlist)


class RustTestTempDirTest(unittest.TestCase):
    def test_unallowlisted_test_target_is_refused_then_repaired(self):
        # HARNESS-11: a known bad state is refused, the repair passes.
        with tempdirs.TemporaryDirectory(prefix='tlx-tempdirs-') as tmp:
            root = Path(tmp)
            write(root, TEST_TARGET, CALL)
            bad = problems(root)
            self.assertEqual(bad, [f'{TEST_TARGET}: unallowlisted env::temp_dir call in a Rust test; use tlx_testkit::TempDir'])
            write(root, TEST_TARGET, 'fn caller() { let dir = tlx_testkit::TempDir::new("scratch"); }\n')
            self.assertEqual(problems(root), [])
            write(root, TEST_TARGET, CALL)
            self.assertEqual(problems(root, {TEST_TARGET}), [])

    def test_cfg_test_module_in_a_source_file_is_refused(self):
        with tempdirs.TemporaryDirectory(prefix='tlx-tempdirs-') as tmp:
            root = Path(tmp)
            write(root, SRC_FILE, CALL + '#[cfg(test)]\nmod tests {\n    #[test]\n    fn t() { let p = std::env::temp_dir(); }\n}\n')
            self.assertTrue(any('unallowlisted' in problem for problem in problems(root)))
            # Production code is outside the scan (the reviewed production
            # exceptions keep their fallback).
            write(root, SRC_FILE, CALL)
            self.assertEqual(problems(root), [])

    def test_comments_doc_comments_and_literals_are_ignored(self):
        with tempdirs.TemporaryDirectory(prefix='tlx-tempdirs-') as tmp:
            root = Path(tmp)
            mentions = (
                '// std::env::temp_dir()\n'
                '/// Doc comment mentioning std::env::temp_dir().\n'
                '/* nested /* std::env::temp_dir() */ comment */\n'
                'const PLAIN: &str = "std::env::temp_dir()";\n'
                'const RAW: &str = r#"env::temp_dir()"#;\n'
                "const CHAR: char = '\"';\n"
                "fn lifetime<'a>(s: &'a str) -> &'a str { s }\n"
                'fn caller() { let dir = tlx_testkit::TempDir::new("scratch"); }\n'
            )
            write(root, TEST_TARGET, mentions)
            self.assertEqual(problems(root), [])
            # Refusal trigger: the same file with a real call is rejected, so the
            # control above proves the stripper, not an empty scan.
            write(root, TEST_TARGET, mentions + CALL)
            self.assertTrue(any('unallowlisted' in problem for problem in problems(root)))

    def test_temp_dir_new_passes(self):
        with tempdirs.TemporaryDirectory(prefix='tlx-tempdirs-') as tmp:
            root = Path(tmp)
            write(root, TEST_TARGET, 'fn t() {\n    let dir = tlx_testkit::TempDir::new("scratch");\n    let _ = dir.child_path("meta");\n}\n')
            self.assertEqual(problems(root), [])

    def test_stale_and_missing_allowlist_entries_are_errors(self):
        with tempdirs.TemporaryDirectory(prefix='tlx-tempdirs-') as tmp:
            root = Path(tmp)
            write(root, TEST_TARGET, 'fn t() { let dir = tlx_testkit::TempDir::new("scratch"); }\n')
            stale = problems(root, {TEST_TARGET})
            self.assertEqual(stale, [f'{TEST_TARGET}: stale allowlist entry (no scoped env::temp_dir call)'])
            write(root, TEST_TARGET, CALL)
            self.assertEqual(problems(root, {TEST_TARGET}), [])
            missing = problems(root, {TEST_TARGET, 'crates/foo/tests/absent.rs'})
            self.assertEqual(missing, ['crates/foo/tests/absent.rs: allowlisted Rust test file is missing'])

    def test_out_of_line_cfg_test_module_is_refused_then_repaired(self):
        # `#[cfg(test)] mod tests;` in `src/lib.rs` with the call in
        # `src/tests.rs` must be scanned as a whole test file (the repository
        # uses this layout, e.g. crates/tlx-runtime/src/io/mod.rs).
        with tempdirs.TemporaryDirectory(prefix='tlx-tempdirs-') as tmp:
            root = Path(tmp)
            write(root, 'crates/foo/src/lib.rs', '#[cfg(test)]\nmod tests;\n')
            write(root, 'crates/foo/src/tests.rs', CALL)
            found = problems(root)
            self.assertTrue(any(TEST_TARGET.split('/tests/')[0] + '/src/tests.rs' in problem and 'unallowlisted' in problem
                                for problem in found), found)
            write(root, 'crates/foo/src/tests.rs', 'fn t() { let dir = tlx_testkit::TempDir::new("scratch"); }\n')
            self.assertEqual(problems(root), [])

    def test_sibling_out_of_line_module_and_scoped_stale_entry(self):
        # A non-`mod.rs` source resolves its test module under `src/<stem>/`.
        with tempdirs.TemporaryDirectory(prefix='tlx-tempdirs-') as tmp:
            root = Path(tmp)
            write(root, 'crates/foo/src/bar.rs', '#[cfg(test)]\nmod tests;\n')
            write(root, 'crates/foo/src/bar/tests.rs', CALL)
            found = problems(root)
            self.assertTrue(any('crates/foo/src/bar/tests.rs' in problem and 'unallowlisted' in problem for problem in found), found)
            # An allowlist entry is stale when the file's only `temp_dir`
            # mention is not a scoped call (a comment/string, or production
            # code), not merely because the identifier appears somewhere.
            write(root, 'crates/foo/src/bar/tests.rs',
                  '// std::env::temp_dir()\nconst NAME: &str = "std::env::temp_dir";\n')
            stale = problems(root, {'crates/foo/src/bar/tests.rs'})
            self.assertEqual(stale, ['crates/foo/src/bar/tests.rs: stale allowlist entry (no scoped env::temp_dir call)'])
            # Repair: the real call makes the reviewed exception valid again.
            write(root, 'crates/foo/src/bar/tests.rs', CALL)
            self.assertEqual(problems(root, {'crates/foo/src/bar/tests.rs'}), [])

    def test_out_of_line_module_with_explicit_path_is_scanned(self):
        # `#[cfg(test)] #[path = "native_plan_tests.rs"] mod tests;` loads a
        # sibling file whose name is not the module name (six existing test
        # modules use this layout).
        with tempdirs.TemporaryDirectory(prefix='tlx-tempdirs-') as tmp:
            root = Path(tmp)
            declaration = '#[cfg(test)]\n#[path = "native_plan_tests.rs"]\nmod tests;\n'
            write(root, 'crates/foo/src/native_plan.rs', declaration)
            write(root, 'crates/foo/src/native_plan_tests.rs', CALL)
            found = problems(root)
            self.assertTrue(any('crates/foo/src/native_plan_tests.rs' in problem and 'unallowlisted' in problem for problem in found), found)
            # Repair.
            write(root, 'crates/foo/src/native_plan_tests.rs', 'fn t() { let dir = tlx_testkit::TempDir::new("scratch"); }\n')
            self.assertEqual(problems(root), [])
            # The explicit path wins over the default `src/native_plan/tests.rs`
            # location: a call there is not loaded by this declaration.
            write(root, 'crates/foo/src/native_plan/tests.rs', CALL)
            write(root, 'crates/foo/src/native_plan_tests.rs', 'fn t() { let dir = tlx_testkit::TempDir::new("scratch"); }\n')
            self.assertEqual(problems(root), [])
            # The attribute block may list `path` before `cfg(test)` too.
            write(root, 'crates/foo/src/native_plan.rs', '#[path = "native_plan_tests.rs"]\n#[cfg(test)]\nmod tests;\n')
            write(root, 'crates/foo/src/native_plan_tests.rs', CALL)
            found = problems(root)
            self.assertTrue(any('crates/foo/src/native_plan_tests.rs' in problem and 'unallowlisted' in problem for problem in found), found)

    def test_real_repository_passes_and_the_allowlist_is_exact(self):
        self.assertEqual(tempdirs.check_rust_test_tempdirs(ROOT), [])
        allow = tempdirs.RUST_TEMP_DIR_ALLOWLIST
        self.assertTrue(allow, 'the reviewed allowlist is empty')
        for rel in sorted(allow):
            path = ROOT / rel
            self.assertTrue(path.is_file(), rel)
            # No stale entry: every reviewed file still contains a call.
            self.assertIn('temp_dir', tempdirs.strip_rust(path.read_text(encoding='utf-8')), rel)
        scanned, counts = tempdirs.scan_rust_test_tempdirs(ROOT)
        self.assertEqual(scanned, [])
        # The scan is not vacuous and every hit it finds is allowlisted.
        self.assertGreater(counts['hits'], 0)
        self.assertLessEqual(counts['hits'], len(allow))


if __name__ == '__main__':
    unittest.main()
