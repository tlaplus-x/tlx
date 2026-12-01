"""Rust lexical spans shared by the source scans (leaf module).

`unsafe_inventory.py` needs to see comments/literals as non-code, and
`tempdirs.py` needs to blank those spans while preserving offsets and line
numbers. Both used to carry their own Rust tokenizer; one lexical fix then had
to be ported to the other (docs/development-standards.md CODE-08). This module
is the single owner of the token boundaries: a trivial iterator over
``Token(kind, start, end)`` spans that covers every character exactly once.

It is deliberately a leaf: no imports from the other ``scripts/`` modules.
"""
import re
from typing import Iterator, NamedTuple

#: Token kinds used by the scans. Comments and literals are the spans a source
#: check must not read as code; ``ident`` is a Rust identifier (including raw
#: identifiers, whose text keeps the ``r#`` prefix); ``other`` is one byte of
#: everything else (whitespace, punctuation, newlines).
LINE_COMMENT = 'line_comment'
BLOCK_COMMENT = 'block_comment'
STRING = 'string'
RAW_STRING = 'raw_string'
CHAR = 'char'
IDENT = 'ident'
OTHER = 'other'

#: Kinds whose characters are not source code for the lexical scans.
NON_CODE = frozenset({LINE_COMMENT, BLOCK_COMMENT, STRING, RAW_STRING, CHAR})


class Token(NamedTuple):
    kind: str
    start: int
    end: int


_RAW_STRING_START = re.compile(r'(?<!\w)(?:br|cr|r)(?P<hashes>#*)"')
_STRING_START = re.compile(r'(?:b|c)?"')
_CHAR = re.compile(r"b?'(?:\\(?:u\{[\da-fA-F_]+\}|x[\da-fA-F]{2}|.)|[^'\\\n])'")
_RAW_ID = re.compile(r'r#\w+')
_IDENT = re.compile(r'[^\W\d]\w*')


def tokens(source):
    """Yield the Rust lexical spans of ``source``, start to end, contiguous.

    Newlines stay inside the span they occur in, so a caller can blank a span
    without moving any later offset or line number.
    """
    pos, size = 0, len(source)
    while pos < size:
        if source.startswith('//', pos):
            end = source.find('\n', pos)
            kind = LINE_COMMENT
            end = size if end < 0 else end
        elif source.startswith('/*', pos):
            kind = BLOCK_COMMENT
            depth, end = 1, pos + 2
            while end < size and depth:
                if source.startswith('/*', end):
                    depth += 1
                    end += 2
                elif source.startswith('*/', end):
                    depth -= 1
                    end += 2
                else:
                    end += 1
        else:
            raw = _RAW_STRING_START.match(source, pos)
            if raw is not None:
                kind = RAW_STRING
                closing = '"' + raw['hashes']
                at = source.find(closing, raw.end())
                end = size if at < 0 else at + len(closing)
            else:
                string = _STRING_START.match(source, pos)
                if string is not None:
                    kind = STRING
                    end = string.end()
                    while end < size:
                        if source[end] == '\\':
                            end = min(end + 2, size)
                        elif source[end] == '"':
                            end += 1
                            break
                        else:
                            end += 1
                else:
                    char = _CHAR.match(source, pos)
                    if char is not None:
                        kind, end = CHAR, char.end()
                    else:
                        raw_id = _RAW_ID.match(source, pos)
                        if raw_id is not None:
                            kind, end = IDENT, raw_id.end()
                        else:
                            ident = _IDENT.match(source, pos)
                            if ident is not None:
                                kind, end = IDENT, ident.end()
                            else:
                                kind, end = OTHER, pos + 1
                        if kind == IDENT:
                            # Python's \w omits combining marks legal in Rust
                            # identifiers; keep the whole token so a keyword
                            # prefix is not mistaken for the keyword.
                            while end < size and ('a' + source[end]).isidentifier():
                                end += 1
        yield Token(kind, pos, end)
        pos = end


def line_of(source, offset):
    """The 1-based line containing ``offset``."""
    return source.count('\n', 0, offset) + 1
