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
        self.assertIn(("'", rust_lex.OTHER), kinds)
        self.assertIn(('a', rust_lex.IDENT), kinds)

    def test_raw_identifier_and_combining_mark_keep_the_whole_identifier(self):
        source = 'fn r#unsafe() {}\nfn unsafe\u0301unsafe() {}\nunsafe {}'
        idents = [source[t.start:t.end] for t in rust_lex.tokens(source) if t.kind == rust_lex.IDENT]
        self.assertIn('r#unsafe', idents)
        self.assertIn('unsafe\u0301unsafe', idents)
        self.assertIn('unsafe', idents)
        self.assertEqual(unsafe_lines(source), [3])

    def test_matching_token_and_top_level_indices_skip_balanced_groups(self):
        source = '(a [ b ]) c { d } ; )'
        tokens = [(token.kind, source[token.start:token.end])
                  for token in rust_lex.tokens(source)
                  if not (token.kind == rust_lex.OTHER and source[token.start:token.end].isspace())]
        top = list(rust_lex.top_level_indices(tokens))
        self.assertEqual([tokens[index][1] for index in top], ['(', 'c', '{', ';', ')'])
        self.assertEqual(rust_lex.matching_token(tokens, 0, '(', ')'), 5)
        self.assertEqual(rust_lex.matching_token(tokens, 7, '{', '}'), 9)
        spans = [(kind, text, index, index) for index, (kind, text) in enumerate(tokens)]
        self.assertEqual(rust_lex.matching_token(spans, 0, '(', ')'), 5)
        self.assertEqual(list(rust_lex.top_level_indices(spans)), top)

    def test_line_comment_stops_before_newline(self):
        source = '// unsafe\nunsafe {}'
        spans = list(rust_lex.tokens(source))
        self.assertEqual(source[spans[0].start:spans[0].end], '// unsafe')
        self.assertEqual(source[spans[1].start:spans[1].end], '\n')
        self.assertEqual(unsafe_lines(source), [2])

    def test_attributed_items_cover_stacked_attributes_and_balanced_items(self):
        source = (
            '#[allow(dead_code)]\n'
            '#[cfg(test)]\n'
            '#[some(flag; {nested})]\n'
            'mod tests {\n'
            '    fn helper() { let s = "}"; }\n'
            '}\n'
            '#[cfg(feature = "x")]\n'
            'mod other;\n'
            '#[cfg(test)]\n'
            'const WIDTHS: [u8; 2] = [0; 2];\n'
        )
        items = list(rust_lex.attributed_items(source))
        self.assertEqual(len(items), 3)
        self.assertEqual([source[start:end] for start, end in items[0].attributes],
                         ['#[allow(dead_code)]', '#[cfg(test)]', '#[some(flag; {nested})]'])
        self.assertEqual(source[items[0].item_start:items[0].item_end],
                         'mod tests {\n    fn helper() { let s = "}"; }\n}')
        self.assertEqual([source[start:end] for start, end in items[1].attributes],
                         ['#[cfg(feature = "x")]'])
        self.assertEqual(source[items[1].item_start:items[1].item_end], 'mod other;')
        self.assertEqual(source[items[2].item_start:items[2].item_end],
                         'const WIDTHS: [u8; 2] = [0; 2];')

    def test_attributed_items_include_nested_attributed_items(self):
        source = 'mod outer {\n    #[cfg(test)]\n    fn inner() {}\n}\n'
        items = list(rust_lex.attributed_items(source))
        self.assertEqual(len(items), 1)
        self.assertEqual([source[start:end] for start, end in items[0].attributes], ['#[cfg(test)]'])
        self.assertEqual(source[items[0].item_start:items[0].item_end], 'fn inner() {}')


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
        self.assertIn('#[path =', stripped)
        self.assertNotIn('native_plan_tests.rs', stripped)
        self.assertIn('tlx_testkit::TempDir', stripped)


if __name__ == '__main__':
    unittest.main()
