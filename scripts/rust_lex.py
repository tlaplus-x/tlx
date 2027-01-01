"""Rust lexical spans shared by the source scans (leaf module).

`unsafe_inventory.py` needs to see comments/literals as non-code, and
`tempdirs.py` and `reduction_inventory.py` need to blank those spans while
preserving offsets and line numbers. They used to carry their own Rust
tokenizer and attributed-item walkers; one lexical fix then had to be ported
to the other (docs/development-standards.md CODE-08). This module is the single
owner of the token boundaries, delimiter matching, top-level token traversal,
and attributed-item spans: a trivial iterator over ``Token(kind, start, end)``
spans that covers every character exactly once.

It is deliberately a leaf: no imports from the other ``scripts/`` modules.
"""
import re
from typing import NamedTuple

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


class AttributedItem(NamedTuple):
    """Character spans of one item and its contiguous outer attributes.

    `attributes` holds the `(start, end)` span of each `#[...]` attribute in
    source order; `item_start` and `item_end` delimit the decorated item, with
    `item_end` just past its terminating `;` or matched `}`.
    """
    attributes: tuple
    item_start: int
    item_end: int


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


def matching_token(tokens_, index, opening, closing):
    """Index of the delimiter matching `opening` at `index`, or None.

    Accepts token records whose first two fields are ``(kind, text)``; the
    attributed-item walker's four-field ``(kind, text, start, end)`` spans and
    a two-field ``(kind, text)`` view therefore share this matcher.
    """
    depth = 0
    for pos in range(index, len(tokens_)):
        kind, text = tokens_[pos][:2]
        if kind != OTHER:
            continue
        if text == opening:
            depth += 1
        elif text == closing:
            depth -= 1
            if depth == 0:
                return pos
    return None


def top_level_indices(tokens_, start=0, end=None):
    """Yield indices of top-level tokens in ``[start, end)``.

    Balanced ``()``, ``[]`` and ``{}`` groups are yielded at their opening
    token and skipped through their matching closer. An unmatched closer is
    yielded like any other top-level token, leaving termination policy to the
    caller.
    """
    if end is None:
        end = len(tokens_)
    closers = {'(': ')', '[': ']', '{': '}'}
    pos = start
    while pos < end:
        kind, text = tokens_[pos][:2]
        yield pos
        if kind == OTHER and text in closers:
            close = matching_token(tokens_, pos, text, closers[text])
            if close is None or close >= end:
                pos += 1
            else:
                pos = close + 1
        else:
            pos += 1


def _item_end_index(tokens_, start):
    parens = brackets = 0
    for pos in range(start, len(tokens_)):
        kind, text, _, _ = tokens_[pos]
        if kind != OTHER:
            continue
        if text == '(':
            parens += 1
        elif text == ')':
            parens = max(parens - 1, 0)
        elif text == '[':
            brackets += 1
        elif text == ']':
            brackets = max(brackets - 1, 0)
        elif parens == 0 and brackets == 0:
            if text == ';':
                return pos
            if text == '{':
                close = matching_token(tokens_, pos, '{', '}')
                if close is None:
                    return None
                if (close + 1 < len(tokens_) and tokens_[close + 1][0] == OTHER
                        and tokens_[close + 1][1] == ';'):
                    return close + 1
                return close
    return None


def attributed_items(source):
    """Yield an :class:`AttributedItem` for every outer-attributed item.

    Stacked attributes are one contiguous block, and punctuation inside later
    attributes, comments or literals does not start the item body. Item
    boundaries cover `;` declarations (including array-type semicolons inside
    brackets) and balanced `{...}` bodies. Scanning continues inside bodies so
    nested attributed items are yielded too.
    """
    toks = [(token.kind, source[token.start:token.end], token.start, token.end)
            for token in tokens(source)
            if token.kind not in (LINE_COMMENT, BLOCK_COMMENT)
            and not (token.kind == OTHER and source[token.start:token.end].isspace())]
    index = 0
    while index < len(toks):
        if not (toks[index][0] == OTHER and toks[index][1] == '#'
                and index + 1 < len(toks)
                and toks[index + 1][0] == OTHER and toks[index + 1][1] == '['):
            index += 1
            continue
        attributes = []
        cursor = index
        while (cursor + 1 < len(toks)
               and toks[cursor][0] == OTHER and toks[cursor][1] == '#'
               and toks[cursor + 1][0] == OTHER and toks[cursor + 1][1] == '['):
            close = matching_token(toks, cursor + 1, '[', ']')
            if close is None:
                break
            attributes.append((toks[cursor][2], toks[close][3]))
            cursor = close + 1
        if not attributes:
            index += 1
            continue
        if cursor >= len(toks):
            break
        end = _item_end_index(toks, cursor)
        if end is not None:
            yield AttributedItem(tuple(attributes), toks[cursor][2], toks[end][3])
        index = cursor
