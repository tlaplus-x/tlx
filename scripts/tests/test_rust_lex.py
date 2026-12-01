"""The shared Rust lexical spans (CODE-08): kinds, offsets and blanking."""
import unittest

import rust_lex
import tempdirs
from unsafe_inventory import unsafe_lines


def joined(source):
    return ''.join(source[t.start:t.end] for t in rust_lex.tokens(source))


class TokensTest(unittest.TestCase):
    def test_tokens_are_contiguous_and_cover_the_source(self):
        source = 'fn f() { let s = "a\\"b"; /* c /* nested */ c */ let c = \'\\n\'; }\n'
        spans = list(rust_lex.tokens(source))
        self.assertEqual(joined(source), source)
        self.assertEqual(spans[0].start, 0)
        self.assertEqual(spans[-1].end, len(source))
        self.assertTrue(all(left.end == right.start for left, right in zip(spans, spans[1:])))
        kinds = {source[t.start:t.end]: t.kind for t in spans}
        self.assertEqual(kinds['/* c /* nested */ c */'], rust_lex.BLOCK_COMMENT)
        self.assertEqual(kinds['"a\\"b"'], rust_lex.STRING)

    def test_raw_byte_and_c_strings_close_on_their_hash_count(self):
        source = 'const R: &str = r###"unsafe " ## still raw"###;\n' \
                 'const B: &[u8] = br#"unsafe"#;\n' \
                 'const C: &CStr = c"unsafe";\n' \
                 'const RC: &CStr = cr##"unsafe"##;\n'
        spans = list(rust_lex.tokens(source))
        raw = [source[t.start:t.end] for t in spans if t.kind == rust_lex.RAW_STRING]
        self.assertEqual(raw, ['r###"unsafe " ## still raw"###', 'br#"unsafe"#', 'cr##"unsafe"##'])
        self.assertEqual(joined(source), source)

    def test_char_literals_and_lifetimes_are_distinguished(self):
        source = "fn lifetime<'a>(s: &'a str) { let q = '\\''; let b = b'\"'; }"
        kinds = {(source[t.start:t.end], t.kind) for t in rust_lex.tokens(source)}
        self.assertIn(("'\\''", rust_lex.CHAR), kinds)
        self.assertIn(("b'\"'", rust_lex.CHAR), kinds)
        # A lifetime marker is punctuation plus an identifier, not a char.
        self.assertIn(("'", rust_lex.OTHER), kinds)
        self.assertIn(('a', rust_lex.IDENT), kinds)

    def test_raw_identifier_and_combining_mark_keep_the_whole_identifier(self):
        source = 'fn r#unsafe() {}\nfn unsafe\u0301unsafe() {}\nunsafe {}'
        idents = [source[t.start:t.end] for t in rust_lex.tokens(source) if t.kind == rust_lex.IDENT]
        self.assertIn('r#unsafe', idents)
        self.assertIn('unsafe\u0301unsafe', idents)
        self.assertIn('unsafe', idents)
        self.assertEqual(unsafe_lines(source), [3])

    def test_line_comment_stops_before_newline(self):
        source = '// unsafe\nunsafe {}'
        spans = list(rust_lex.tokens(source))
        self.assertEqual(source[spans[0].start:spans[0].end], '// unsafe')
        self.assertEqual(source[spans[1].start:spans[1].end], '\n')
        self.assertEqual(unsafe_lines(source), [2])


class StripTest(unittest.TestCase):
    def test_strip_blanks_comments_and_literals_without_moving_offsets(self):
        source = ('// std::env::temp_dir()\n'
                  'const S: &str = "std::env::temp_dir()";\n'
                  'const R: &str = r#"env::temp_dir()"#;\n'
                  '#[cfg(test)]\n#[path = "native_plan_tests.rs"]\nmod tests;\n'
                  'fn f() { let p = tlx_testkit::TempDir::new("x"); }\n')
        stripped = tempdirs.strip_rust(source)
        self.assertEqual(len(stripped), len(source))
        self.assertEqual([i for i, c in enumerate(source) if c == '\n'], [i for i, c in enumerate(stripped) if c == '\n'])
        self.assertNotIn('std::env::temp_dir', stripped)
        self.assertNotIn('env::temp_dir', stripped)
        # The path attribute's value is blanked in place; the raw source still
        # provides it at the same span.
        self.assertIn('#[path =', stripped)
        self.assertNotIn('native_plan_tests.rs', stripped)
        self.assertIn('tlx_testkit::TempDir', stripped)


if __name__ == '__main__':
    unittest.main()
