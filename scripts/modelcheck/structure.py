"""Caller-neutral cfg and counterexample structures (harness F17).

The scripts that read TLC configurations and printed counterexamples —
`tracecheck.py` (the tier-3 counterexample validator), `matrix.py` (the
covering-array driver) and `autosym_mutants.py` (the symmetry mutation test)
— each carried its own copy of the same scanner: the comments of a cfg
stripped, the cfg split into `(keyword, body)` sections, a printed state
split into `(variable, value)` pairs, the loop that closes a lasso
recognized, and the body of the root definition a `SPECIFICATION` names.

Shared here is the *structure* of those five things. Each caller keeps the
policy around it as an explicit adapter at its own side:

- the cfg keywords it recognizes: `tracecheck` reads the shared set,
  `autosym_mutants` also reads `POSTCONDITIONS` and `_PERIODIC` (it re-emits
  the sections of a cfg it patches, so it must see every one of them);
- the syntax it reads and what it takes out of it: a `-tool` message,
  standard output, a `-dump` file, state labels, loops, state dicts;
- how it resolves the root spec and which part of the body it uses;
- whether the printed whitespace inside a value is canonicalized: `state`
  does (a comparison between two engines' printouts), `printed_pairs` does
  not (a value that goes back into generated TLA+, where a string literal
  must keep its own whitespace).

So a difference between two callers is an argument or a thin adapter at the
caller, never a second copy of a scanner.

These scanners are not a TLA+ parser: they read the flat forms TLC and tlx
print — a state is `/\\ v = e` lines — and a cfg's top-level keywords. Code
that needs the specification's real structure goes through the front end
(docs/design.md), not through this module.
"""
import re

# The cfg keywords every caller must see. A caller that needs more passes
# its own tuple to `cfg_sections` (autosym_mutants: POSTCONDITIONS,
# _PERIODIC); the sets are otherwise the same, so a section one caller does
# not recognize is a deliberate difference, not a copied list.
CFG_KEYWORDS = ("CONSTANTS", "CONSTANT", "INIT", "NEXT", "SPECIFICATION", "INVARIANTS", "INVARIANT", "PROPERTIES",
                "PROPERTY", "CONSTRAINTS", "CONSTRAINT", "ACTION_CONSTRAINTS", "ACTION_CONSTRAINT", "SYMMETRY", "VIEW",
                "ALIAS", "CHECK_DEADLOCK", "POSTCONDITION", "TYPE_CONSTRAINT", "TYPE")


def strip_comments(text):
    """`text` without its TLA+ comments: `(* ... *)` (up to the first `*)`)
    and `\\*` to the end of its line. Block comments first: a `\\*` inside
    one is part of that comment, not the start of a line comment."""
    text = re.sub(r"\(\*.*?\*\)", " ", text, flags=re.S)
    return re.sub(r"\\\*[^\n]*", "", text)


def cfg_sections(cfg, keywords=CFG_KEYWORDS):
    """A cfg as `[(keyword, body)]` in text order, its comments removed.
    `keywords`: the section keywords to split at, in addition to those of
    `CFG_KEYWORDS` a caller needs. (A keyword inside a body splits it: these
    scanners know the cfg's top-level layout, not which words a spec may use
    as a value.)"""
    text = strip_comments(cfg)
    pattern = r"(?m)(?<![\w])(" + "|".join(sorted(keywords, key=len, reverse=True)) + r")(?![\w])"
    parts = re.split(pattern, text)
    return [(parts[i], parts[i + 1]) for i in range(1, len(parts) - 1, 2)]


def cfg_names(sections, *keywords):
    """The names the bodies of the given section keywords hold (`INIT Init`
    is one name, `CONSTANTS A B` two)."""
    return [n for k, body in sections if k in keywords for n in body.split()]


def has_view_or_symmetry(cfg, keywords=CFG_KEYWORDS):
    """Whether `cfg` declares a non-commented VIEW or SYMMETRY section."""
    return bool(cfg_names(cfg_sections(cfg, keywords), "VIEW", "SYMMETRY"))


def printed_pairs(text):
    """A printed state as `[(variable, value)]`: its `/\\ v = e` lines, a
    value that was broken over several lines joined into one (the lines
    after the first continue it, an empty one does not), the value keeping
    the whitespace it was printed with (see `state`)."""
    pairs = []
    for part in re.split(r"^/\\ ", text.strip("\n"), flags=re.M):
        if not part.strip():
            continue
        var, _, value = part.partition(" = ")
        lines = [line.strip() for line in value.splitlines()]
        pairs.append((var.strip(), " ".join(lines[:1] + [line for line in lines[1:] if line])))
    return pairs


def canonical(value):
    """A printed value with its whitespace collapsed: the same value is
    printed with different line breaks and indentation in different runs."""
    return " ".join(value.split())


def state(text):
    """A printed state as `[(variable, value)]` with canonicalized values:
    the form to compare two engines' printouts with."""
    return [(var, canonical(value)) for var, value in printed_pairs(text)]


# The stuttering marker of a counterexample header (the last state is the
# loop: nothing follows it) and the two ways TLC prints a back edge: with
# -tool the index comes first (`3: Back to state: <A>`), without it after
# the phrase (`Back to state 3: <A>`, the form tlx prints too).
STUTTER = re.compile(r"(?:^|: )Stuttering")
BACK_TO_STATE = (re.compile(r"^(\d+): Back to state"), re.compile(r"^Back to state (\d+):"))


def loop_target(head):
    """The loop a counterexample header `head` names: "stutter" for a
    stuttering last state, the 1-based index of the state a lasso closes on,
    or None for the header of a plain state. (A back edge first: its label is
    the closing step's action, which a stuttering state has none of.)"""
    for pattern in BACK_TO_STATE:
        if m := pattern.match(head):
            return int(m.group(1))
    if STUTTER.search(head):
        return "stutter"
    return None


def definition(text, op, preserve_columns=False):
    """The body of the 0-ary definition `op == ...` in a module's `text`,
    its line comments removed and a trailing line of `=` signs dropped, or
    None. The body ends at the next line that starts in column 0: TLA+ joins
    a definition with its indented lines. `preserve_columns` pads a body that
    begins on the `==` line so its first line keeps its source column (needed
    by same-column bulleted layouts)."""
    m = re.search(r"^%s\s*==(.*?)(?=^\S|\Z)" % re.escape(op), text, re.M | re.S)
    if not m:
        return None
    body = re.sub(r"\\\*.*", "", m.group(1))
    if preserve_columns:
        first_line = body.partition("\n")[0]
        if first_line.strip():
            line_start = text.rfind("\n", 0, m.start(1)) + 1
            body = " " * (m.start(1) - line_start) + body
    return re.sub(r"^\s*=+\s*$", "", body, flags=re.M)


IDENT = re.compile(r"[A-Za-z_]\w*")


def _skip_literal(text, i):
    """Index after a TLA+ string or comment starting at `i`, else `i`."""
    if text.startswith("\\*", i):
        end = text.find("\n", i)
        return len(text) if end < 0 else end
    if text.startswith("(*", i):
        depth, j = 1, i + 2
        while j < len(text) and depth:
            if text.startswith("(*", j):
                depth, j = depth + 1, j + 2
            elif text.startswith("*)", j):
                depth, j = depth - 1, j + 2
            else:
                j += 1
        return j
    if text[i] == '"':
        j = i + 1
        while j < len(text):
            if text[j] == "\\":
                j += 2
            elif text[j] == '"':
                return j + 1
            else:
                j += 1
        return len(text)
    return i


def _top_level_offsets(text, start=0):
    """Yield source offsets at bracket depth 0 (outside literals/comments
    and balanced `() [] {} <<>>`)."""
    i, depth = start, 0
    while i < len(text):
        j = _skip_literal(text, i)
        if j != i:
            i = j
            continue
        if text.startswith("<<", i):
            depth, i = depth + 1, i + 2
            continue
        if text.startswith(">>", i):
            depth, i = max(0, depth - 1), i + 2
            continue
        c = text[i]
        if c in "([{":
            depth, i = depth + 1, i + 1
            continue
        if c in ")]}":
            depth, i = max(0, depth - 1), i + 1
            continue
        if depth == 0:
            yield i
        i += 1


def _segments(text, predicate):
    """Split `text` where `predicate(i, line_leading, column)` is positive at
    bracket depth 0 (the value is the operator length), or stop at "stop"."""
    parts, start = [], 0
    for i in _top_level_offsets(text):
        if i < start:
            continue
        line_start = text.rfind("\n", 0, i) + 1
        prefix = text[line_start:i]
        action = predicate(i, not prefix.strip(), len(prefix))
        if action == "stop":
            break
        if action > 0:
            parts.append(text[start:i])
            start = i + action
    parts.append(text[start:])
    return parts


def split_top_level(text, operator):
    """Split `text` at depth-0 occurrences of `operator` (outside literals,
    comments and delimiters), yielding the raw segments."""
    return _segments(text, lambda i, line_leading, column: len(operator) if text.startswith(operator, i) else 0)


def strip_outer_parens(text):
    """`text` with balanced outermost parentheses removed."""
    s = text
    while True:
        lead = _first_index(s)
        if lead is None or s[lead] != "(":
            return s
        depth, i = 1, lead + 1
        while i < len(s) and depth:
            j = _skip_literal(s, i)
            if j != i:
                i = j
                continue
            if s[i] == "(":
                depth += 1
            elif s[i] == ")":
                depth -= 1
            i += 1
        if depth != 0 or s[i:].strip():
            return s
        s = s[lead + 1:i - 1]


def _first_index(text):
    i = 0
    while i < len(text):
        j = _skip_literal(text, i)
        if j != i:
            i = j
            continue
        if not text[i].isspace():
            return i
        i += 1
    return None


def _quantifier_at(text, i):
    return (text.startswith("\\E", i) or text.startswith("\\A", i)) and (
        i + 2 == len(text) or not (text[i + 2].isalnum() or text[i + 2] == "_"))


def _scoped_at(text, i):
    """Whether a TLA+ scoped expression starts at `i` (`IF`, `LET`, `CASE`)."""
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] == "_"):
        return False
    for keyword in ("IF", "LET", "CASE"):
        end = i + len(keyword)
        if text.startswith(keyword, i) and (end == len(text) or not (text[end].isalnum() or text[end] == "_")):
            return True
    return False


def _split_disjunction(text):
    """Split a TLA+ formula at top-level disjunction operators (`\\/` and
    bulleted lists), without splitting inside quantifiers or scoped
    `IF` / `LET` / `CASE` expressions. A bulleted outer list is split only at
    its same-column bullets so each complete item is handled recursively."""
    lead = _first_index(text)
    if lead is None:
        return [text]
    if text.startswith("/\\", lead):
        return [text]
    bulleted = text.startswith("\\/", lead) and "\n" in text and not text[:lead].strip()
    if bulleted:
        first_line = text.rfind("\n", 0, lead) + 1
        first_col = len(text[first_line:lead])

        def predicate(i, line_leading, column):
            # Outer bullets are same-column line leaders; inline disjunctions
            # in each item belong to that complete item and are handled
            # recursively after the outer list is split.
            return 2 if (line_leading and column == first_col
                         and text.startswith("\\/", i)) else 0
    else:
        def predicate(i, line_leading, column):
            if _quantifier_at(text, i) or _scoped_at(text, i):
                return "stop"
            return 2 if text.startswith("\\/", i) else 0
    return _segments(text, predicate)


def _leading_exists(text):
    """`(prefix, body)` for a leading bounded `\\E ... : body`, else None."""
    if not re.match(r"\\E(?![A-Za-z0-9_])", text):
        return None
    for i in _top_level_offsets(text, start=2):
        if text[i] == ":" and not text.startswith(":>", i):
            return text[:i + 1].strip(), text[i + 1:].strip()
    return None


def _normalize_conjunction(text):
    """Turn a leading bulleted conjunction list into a parenthesized formula."""
    s = text.strip()
    lead = _first_index(s)
    if lead is not None and s.startswith("/\\", lead):
        parts = [part.strip() for part in split_top_level(s, "/\\") if part.strip()]
        if parts:
            return " /\\ ".join(f"({part})" for part in parts)
    return s


def action_disjuncts(expr, spec_text, _active=frozenset(), opaque=frozenset()):
    """Top-level action disjuncts of TLA+ formula `expr` (TLC getActions
    splitting): expands 0-ary definitions with a cycle guard, distributes
    leading bounded existentials and splits top-level `\\/` lists. Names in
    `opaque` (configured operator overrides) are kept so TLC resolves them."""
    text = strip_outer_parens(strip_comments(expr))
    probe = text.strip()
    if not probe:
        return []
    if IDENT.fullmatch(probe):
        if probe not in opaque and probe not in _active:
            body = definition(spec_text, probe, preserve_columns=True)
            if body is not None:
                return action_disjuncts(body, spec_text, _active | {probe}, opaque)
        return [probe]
    existential = _leading_exists(probe)
    if existential is not None:
        prefix, body = existential
        branches = action_disjuncts(body, spec_text, _active, opaque)
        return [f"{prefix} ({branch})" for branch in branches] if branches else [_normalize_conjunction(probe)]
    parts = [part for part in _split_disjunction(text) if part.strip()]
    if len(parts) > 1:
        out = []
        for part in parts:
            out.extend(action_disjuncts(part, spec_text, _active, opaque))
        return out
    return [_normalize_conjunction(probe)]
