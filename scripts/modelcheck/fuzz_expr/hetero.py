"""Deterministic semantic probes and the D-31 classifier.

Three families share a fixed quota, independent of the random typed
productions and never filtered by the expected outcome: heterogeneous kind
comparisons, set literals that hold infinite-domain functions (#473), and
nested folds whose innermost step fails (#467). The classifier recognizes the
documented TLC function-comparison defect.
"""
import re

from .exprtypes import BOOL, INT, MV, STR, base
from .node import INT_MAX, Node, P

# A deterministic quota, independent of the random typed productions. Keep the
# individual nodes structured so the existing lifter and shrinker can operate.
HETERO_EVERY = 4
# All other dedicated probe families share two of twelve index slots (residues
# 1 and 7), keeping 7/12 of the stream for ordinary random cases (CODE-14).
ADVERSARIAL_EVERY = 6
ADVERSARIAL_OFFSET = 1
MIXED = ("mixed",)
HETERO_TYPES = (("rec", (("a", INT(2)), ("b", INT(2)))), ("tup", (INT(2),)),
                ("set", INT(2), 2), ("fcn", INT(2), INT(2), 2), STR, INT(2), MV)
HETERO_OPS = ("cup", "cap", "difference", "subseteq", "in", "SUBSET", "UNION",
              "Cardinality", "CHOOSE", "application", "DOMAIN", "builder", "map", "EXCEPT")


def heterogeneous(g, index, state=False):
    """(probe, inputs) for different-kind comparisons and successful storage.

    Cycle through every operator and every pair of kinds; shuffle operands and
    vary literals using the campaign RNG. Some pairs are comparable (notably
    model values), others must error. Never filter by the expected outcome.
    """
    pairs = [(a, b) for a in range(len(HETERO_TYPES)) for b in range(a + 1, len(HETERO_TYPES))]
    a, b = pairs[(index // len(HETERO_OPS) + index % len(HETERO_OPS)) % len(pairs)]
    kinds = [HETERO_TYPES[a], HETERO_TYPES[b]]
    g.rng.shuffle(kinds)
    elems = [g.literal(t) for t in kinds]
    for e in elems:
        e.tag = "heterogeneous-element"
    # Most state probes store atoms separately, so fingerprinting a mixed
    # set/domain cannot mask the selected operation. Every fourth probe also
    # stores the collections themselves to exercise normalization in storage.
    inputs = {}
    if state and index % 4 != 0:
        inputs = {"vLeft": elems[0], "vRight": elems[1]}
        elems = [Node(P(v), [], n.ty, ref=v) for v, n in inputs.items()]
    st = ("set", MIXED, 2)
    s = g.enum("{", "}", elems, st, lit=True)
    t = g.enum("{", "}", [elems[0]], ("set", MIXED, 1), lit=True)
    f = Node(P("(", 0, " :> ", 1, " @@ ", 2, " :> ", 3, ")"),
             [elems[0], elems[1], elems[1], elems[0]], ("fcn", MIXED, MIXED, 2), lit=not inputs)
    values = Node(P("(1 :> ", 0, " @@ 2 :> ", 1, ")"), elems, ("fcn", INT(2), MIXED, 2), lit=not inputs)
    if not inputs:
        inputs = {"vS": s, "vT": t, "vF": f, "vValues": values}
        if state:
            s, t, f, values = [Node(P(v), [], n.ty, ref=v) for v, n in inputs.items()]
    op = HETERO_OPS[index % len(HETERO_OPS)]
    if op in ("cup", "cap", "difference", "subseteq"):
        token = {"cup": r"\cup", "cap": r"\cap", "difference": "\\", "subseteq": r"\subseteq"}[op]
        n = Node(P("(", 0, f" {token} ", 1, ")"), [s, t], BOOL if op == "subseteq" else st)
    elif op == "in":
        n = Node(P("(", 0, " \\in ", 1, ")"), [elems[g.rng.randrange(2)], s], BOOL)
    elif op == "SUBSET":
        n = Node(P("(SUBSET ", 0, ")"), [s], ("set", st, 4))
    elif op == "UNION":
        n = Node(P("(UNION {", 0, ", ", 1, "})"), [s, t], st)
    elif op == "Cardinality":
        n = Node(P("Cardinality(", 0, ")"), [s], INT(2))
    elif op == "CHOOSE":
        n = Node(P("(CHOOSE h \\in ", 0, " : TRUE)"), [s], MIXED, binds=("h",))
    elif op == "application":
        n = Node(P("(", 0, ")[", 1, "]"), [f, elems[g.rng.randrange(2)]], MIXED)
    elif op == "DOMAIN":
        n = Node(P("(DOMAIN ", 0, ")"), [f], st)
    elif op == "builder":
        n = Node(P("{h \\in ", 0, " : h \\in ", 1, "}"), [s, t], st, binds=("h",))
    elif op == "map":
        n = Node(P("{", 0, "[h] : h \\in DOMAIN ", 0, "}"), [values], st, binds=("h",))
    else:
        n = Node(P("[", 0, " EXCEPT ![", 1, "] = ", 2, "]"), [f, elems[0], elems[1]], f.ty)
    n.tag = "heterogeneous:" + op
    return n, inputs


# Documented TLC defects remain visible to the semantic comparator.
HETERO_OPEN = {
    "heterogeneous-function-comparison-defect": "D-31 (extends D-18): TLC's record receiver rejects non-record functions even when domain sizes differ",
    "tlc-union-size-defect": "D-38: TLC sizes (normalizes) an infinite-domain function while taking IsFiniteSet of a union; tlx answers without normalizing",
}

# The `IsFiniteSet` union probes of #473 hit the pinned TLC's size defect (D-38);
# the campaign expects exactly that oracle error and tlx's TRUE answer.
ORACLE_SIZE_ERROR = "Attempted to compute the number of elements in the overridden value Int."
UNION_PROBES = ("infinite_fn_isfiniteset:is_finite_set_union_rhs",
                "infinite_fn_isfiniteset:is_finite_set_union_lhs")


# An infinite-domain function constructor (`[i \in Int |-> e]`) has no bounded
# shape: these probes exist precisely because no finite type describes it.
INFINITE_FN = ("fcn", MIXED, MIXED, 0)


def _fn_construct(domain, body):
    """A function constructor over an infinite (`Int`, `Nat`, `STRING`) domain."""
    return Node(P(f"[i \\in {domain} |-> {body}]"), [], INFINITE_FN)


def _elements(g, elems, ty=MIXED):
    """A set literal of probe elements (never lifted: an infinite value cannot
    be stored in an initial state)."""
    return g.enum("{", "}", elems, ("set", ty, len(elems)))


INFINITE_VARIANTS = (
    "is_finite_set_int_fn", "is_finite_set_nat_fn", "is_finite_set_atoms",
    "is_finite_set_union_rhs", "is_finite_set_union_lhs", "is_finite_set_wide_intervals",
    "is_finite_set_cross_empty", "member_union_lhs", "cardinality_int_fn", "tostring_int_fn",
)


def infinite_enum(g, index):
    """A set literal holding infinite-domain functions or incomparable atoms.

    `IsFiniteSet` must not normalize its argument, so a set literal with such
    elements has to answer without enumerating `Int` (#473). The other
    operators wrap the same literal: `IsFiniteSet`, membership and `\\X {}` must
    stay lazy, while `Cardinality` and `ToString` normalize and must fail. The
    two `\\cup` orders are the documented pinned-oracle difference D-38: TLC
    sizes the infinite-domain function while tlx answers TRUE, so the campaign
    classifier expects exactly that error/value pair.

    Returns `(probe, inputs)` like `heterogeneous`; these probes store no
    inputs because an infinite-domain value cannot be fingerprinted.
    """
    r = g.rng
    ints = [_fn_construct("Int", "1"), _fn_construct("Int", "2")]
    nats = [_fn_construct("Nat", "1"), _fn_construct("STRING", '"a"')]
    atoms = [Node(P("1"), [], INT(1)), Node(P('"a"'), [], STR), Node(P("TRUE"), [], BOOL)]
    extras = (Node(P("2"), [], INT(1)), Node(P("m2"), [], MV), Node(P("FALSE"), [], BOOL))
    atoms += list(r.sample(extras, r.randint(0, 2)))
    mv = _elements(g, [Node(P("m1"), [], MV)])
    pair = _elements(g, ints, INFINITE_FN)
    nat_pair = _elements(g, nats, INFINITE_FN)
    union_rhs = Node(P("(", 0, " \\cup ", 1, ")"), [mv, pair], ("set", MIXED, 3))
    union_lhs = Node(P("(", 0, " \\cup ", 1, ")"), [pair, mv], ("set", MIXED, 3))
    wide = Node(P("{1..2147483647, 0..2147483647}"), [], ("set", INT(INT_MAX), 2))
    variants = {
        "is_finite_set_int_fn": lambda: Node(P("IsFiniteSet(", 0, ")"), [pair], BOOL),
        "is_finite_set_nat_fn": lambda: Node(P("IsFiniteSet(", 0, ")"), [nat_pair], BOOL),
        "is_finite_set_atoms": lambda: Node(P("IsFiniteSet(", 0, ")"), [_elements(g, atoms)], BOOL),
        "is_finite_set_union_rhs": lambda: Node(P("IsFiniteSet(", 0, ")"), [union_rhs], BOOL),
        "is_finite_set_union_lhs": lambda: Node(P("IsFiniteSet(", 0, ")"), [union_lhs], BOOL),
        "is_finite_set_wide_intervals": lambda: Node(P("IsFiniteSet(", 0, ")"), [wide], BOOL),
        "is_finite_set_cross_empty": lambda: Node(P("IsFiniteSet(", 0, " \\X {})"), [pair], BOOL),
        "member_union_lhs": lambda: Node(P("m1 \\in ", 0), [union_lhs], BOOL),
        "cardinality_int_fn": lambda: Node(P("Cardinality(", 0, ")"), [pair], INT(2)),
        "tostring_int_fn": lambda: Node(P("ToString(", 0, ")"), [pair], STR),
    }
    name = INFINITE_VARIANTS[index % len(INFINITE_VARIANTS)]
    make = variants[name]
    n = make()
    n.tag = "infinite_fn_isfiniteset:" + name
    return n, {}


POISON_FORMS = ("foldset", "foldleft", "foldright", "foldseq", "recursive", "branch")
POISON_DEPTHS = (6, 7, 8)


def poisoned_fold(g, index):
    """A fold chain whose innermost step fails (#467).

    Each level folds over a two-element collection with an operator that
    either evaluates the previous level or ignores the accumulator, so a
    deferred error is reached through every level. Every level binds fresh
    operator and formal names: a nested lambda or local operator that reuses an
    enclosing formal is a multiply-defined symbol for SANY. The depth is bounded
    so the probe stays cheap once the error is memoized and TLC finishes in
    about a second. Returns `(probe, inputs)`.
    """
    depth = POISON_DEPTHS[index % len(POISON_DEPTHS)]
    # The tag names the outermost form; inner levels rotate through the rest.
    # `FoldSet`/`FoldSeq`/`FoldRight` fold with the operator's first formal as
    # the element and the second as the accumulator; `FoldLeft` is the other
    # way round. Every level binds fresh names (a nested formal that reuses an
    # enclosing one is a multiply-defined symbol for SANY).
    form = POISON_FORMS[index % len(POISON_FORMS)]
    r = g.rng
    e = Node(P("(1 \\div 0)"), [], INT(1))
    for k in range(depth):
        pick = (index + k) % len(POISON_FORMS)
        x, a = f"x{k}", f"a{k}"
        if pick == 0:
            e = Node(P(f"FoldSet(LAMBDA {x}, {a} : IF {a} = 1 THEN ", 0, f" ELSE {x}, 0, {{1, 2}})"), [e], INT())
        elif pick == 1:
            e = Node(P(f"FoldLeft(LAMBDA {a}, {x} : IF {x} = 1 THEN ", 0, f" ELSE {a}, 0, <<1, 2>>)"), [e], INT())
        elif pick == 2:
            e = Node(P(f"FoldRight(LAMBDA {x}, {a} : IF {a} = 2 THEN ", 0, f" ELSE {x}, <<1, 2>>, 0)"), [e], INT())
        elif pick == 3:
            e = Node(P(f"FoldSeq(LAMBDA {x}, {a} : IF {a} = 1 THEN ", 0, f" ELSE {x}, 0, <<1, 2>>)"), [e], INT())
        elif pick == 4:
            op, rem, e_ = f"Loop{k}", f"rem{k}", f"e{k}"
            e = Node(P(f"(LET RECURSIVE {op}(_, _) {op}({a}, {rem}) == IF {rem} = {{}} THEN {a} "
                       f"ELSE {op}(IF (CHOOSE {e_} \\in {rem} : TRUE) = 1 THEN ", 0,
                       f" ELSE {a}, {rem} \\ {{CHOOSE {e_} \\in {rem} : TRUE}}) IN {op}(0, {{1, 2}}))"), [e], INT())
        else:
            e = Node(P(f"FoldSet(LAMBDA {x}, {a} : IF {a} = 2 THEN {x} ELSE ", 0, ", 0, {1, 2})"), [e], INT())
    if r.random() < 0.5:
        zname = f"ProbeZ{r.randrange(1000)}"
        e = Node(P(f"(LET {zname} == {r.randrange(10)} IN ", 0, ")"), [e], INT())
    e.tag = "nested_poisoned_fold:" + form
    return e, {}


def heterogeneous_function_kinds(n):
    """Kinds at a mixed set/domain boundary, not nested function values."""
    kinds = []
    def kind(node):
        t = node.get("t", [None])
        # D-31 probes compare records (string domains) with integer-domain
        # tuples/functions. A same-domain function with incompatible mapped
        # values must not be mistaken for this defect.
        if t[0] == "fcn" and (len(t) < 2 or t[1][0] != "int"):
            return "fcn-other-domain"
        return t[0]
    def walk(node):
        t = node.get("t", [])
        ks = node.get("k", [])
        parts = node.get("p", [])
        if (len(t) > 1 and t[0] == "set" and tuple(t[1]) == ("mixed",)
                and parts and parts[0] == "{"
                and all(isinstance(p, int) or p in ("{", "}", ", ") for p in parts)):
            if ks and all(k.get("t", [None])[0] != "set" for k in ks):
                kinds.extend(kind(k) for k in ks)
        if len(t) > 2 and t[0] == "fcn":
            # The generator's explicit mixed-domain constructor. DOMAIN,
            # application and EXCEPT all consume these keys without a set
            # literal node. Do not collect the function's mapped values.
            if (tuple(t[1]) == ("mixed",) and len(ks) == 4
                    and parts == ["(", 0, " :> ", 1, " @@ ", 2, " :> ", 3, ")"]):
                kinds.extend(kind(k) for k in ks[::2])
            # The generated set-map obtains its elements from this range.
            if (tuple(t[2]) == ("mixed",) and len(ks) == 2
                    and parts == ["(1 :> ", 0, " @@ 2 :> ", 1, ")"]):
                kinds.extend(kind(k) for k in ks)
        for k in node.get("k", []):
            walk(k)
    walk(n)
    return kinds


def function_comparison_defect(kinds, diagnostic):
    """Require function-only operands and TLC's record-receiver comparison diagnostic."""
    return ("rec" in kinds and len(set(kinds)) >= 2 and set(kinds) <= {"rec", "tup", "seq", "fcn"}
            and bool(re.search(r"Attempted to (?:compare|check equality of) record:", diagnostic)))


def known_expression(f):
    # Compiled/interpreter disagreements, timeouts and crashes are never a known
    # oracle difference.
    tag = (f.get("node") or {}).get("g", "")
    if tag in UNION_PROBES:
        if (f.get("layer") == "interp-vs-tlc" and f.get("kind") == "error-vs-value"
                and (f.get("tlc") or [None])[0] == "err" and ORACLE_SIZE_ERROR in f["tlc"][1]
                and (f.get("tlx") or [None])[0] == "ok" and f["tlx"][1] == "TRUE"):
            return "tlc-union-size-defect"
    if (f.get("layer") == "interp-vs-tlc" and f.get("kind") == "error-vs-value"
            and f.get("tlc", [None])[0] == "err" and f.get("tlx", [None])[0] == "ok"
            and function_comparison_defect(heterogeneous_function_kinds(f.get("node", {})), f["tlc"][1])):
        return "heterogeneous-function-comparison-defect"
    return None



# --- Adversarial KeepLazy deferral and totality/hoisting probes -----------
#
# These deterministic probes own dedicated slots of the expression index
# stream. Their nodes stay structured so the existing lifter and shrinker can
# operate on them, and their tags name every sub-variant for coverage reports.

KEEP_LAZY_VARIANTS = ("div_receiver", "div_strict", "oob_receiver", "oob_strict",
                      "cmp_receiver", "cmp_strict", "card_receiver", "card_strict",
                      "lazy_fn_both", "memo_repeated", "rec_receiver")
KEEP_LAZY_DEFS = ("Wrap(a, b) == [i \\in {1, 2} |-> IF i = 1 THEN a ELSE b]",
                  "Strict(f) == (f = f)")
REC_RECEIVER_DEF = ("RECURSIVE R(_)\n"
                    "R(n) == IF n = 0 THEN [a |-> [i \\in {1, 2} |-> IF i = 1 THEN 1 ELSE 1 \\div 0], b |-> 42] "
                    "ELSE R(n - 1)")
KEEP_LAZY_LET = "(LET Wrap(a, b) == [i \\in {1, 2} |-> IF i = 1 THEN a ELSE b]"

TOTALITY_VARIANTS = ("empty_first_div", "empty_second_div", "empty_bounds_mixed",
                     "filter_partial", "filter_nonbool", "sibling_hoist",
                     "choose_hoist", "def_sid_shortcircuit", "filter_lazy")

VALUE_PARITY_VARIANTS = ("reflexive_rec_tuple", "reflexive_let_tuple",
                         "subset_interval_huge", "subset_partial_filter",
                         "lazy_fcn_field", "record_unselected_field",
                         "seq_non_set", "record_set_non_set",
                         "multi_use_let_shortcircuit", "conditional_except_absent",
                         "lazy_fcn_field_total")

# Expected result expressions of the non-erroring dedicated probes. The labels
# `v0` name the first lifted state-variable input (see `_stateify_root`).
# Probes whose evaluation is expected to fail (div_strict, oob_strict,
# cmp_strict, card_strict, lazy_fn_both, empty_* ongoing divergence probes,
# reflexive_* lazy errors, lazy_fcn_field) intentionally have no entry: their
# invariant would never be reached because the update fails first.
_PROBE_EXPECTED = {
    "keep_lazy_defer:div_receiver": "v0",
    "keep_lazy_defer:oob_receiver": "v0",
    "keep_lazy_defer:cmp_receiver": "v0",
    "keep_lazy_defer:card_receiver": "v0",
    "keep_lazy_defer:memo_repeated": "6",
    "keep_lazy_defer:rec_receiver": "42",
    "totality_and_hoist:def_sid_shortcircuit": "TRUE",
    "totality_and_hoist:filter_lazy": "TRUE",
    "value_parity:subset_interval_huge": "TRUE",
    "value_parity:subset_partial_filter": "FALSE",
    "value_parity:lazy_fcn_field_total": "TRUE",
    "value_parity:record_unselected_field": "42",
    "value_parity:seq_non_set": "TRUE",
    "value_parity:record_set_non_set": "FALSE",
    "value_parity:multi_use_let_shortcircuit": "TRUE",
    "value_parity:conditional_except_absent": "TRUE",
}


def probe_expected(node):
    """Expected result Node of a non-erroring dedicated probe, or None.

    A probe that fails during evaluation leaves `r` at its initial value, so it
    has no expected result and no invariant is emitted for it.
    """
    text = _PROBE_EXPECTED.get(node.tag)
    if text is None:
        return None
    if text == "v0":
        return Node(P("v0"), [], MIXED, ref="v0")
    return Node(P(text), [], node.ty, lit=True)

_PROBE_TOKEN = re.compile(r"\$(\d+)\$")


def _probe_node(template, kids, ty, tag):
    """A structured Node whose template uses $0$, $1$, ... placeholders.

    A placeholder may occur more than once; every occurrence shares the same
    kid index so lifting and shrinking remain structural.
    """
    parts, pos = [], 0
    for m in _PROBE_TOKEN.finditer(template):
        if m.start() > pos:
            parts.append(template[pos:m.start()])
        parts.append(int(m.group(1)))
        pos = m.end()
    if pos < len(template):
        parts.append(template[pos:])
    n = Node(parts, kids, ty)
    n.tag = tag
    return n


def _literal(text, ty, lit=True):
    return Node(P(text), [], ty, lit=lit)


def _stateify_root(n):
    """Single owner for probe input lifting in state mode.

    Direct closed literal leaf children (`lit` with no children or free
    references) become `(node, inputs)` with unique state-variable references,
    preserving child order. Unsafe children stay inline by their node metadata.
    """
    inputs, new = {}, list(n.kids)
    for i, k in enumerate(new):
        if k.lit and not k.kids and not k.free:
            name = f"v{len(inputs)}"
            inputs[name] = k
            new[i] = Node(P(name), [], k.ty, ref=name)
    if not inputs:
        return n, {}
    m = Node(n.parts, new, n.ty, n.binds, lit=n.lit, svals=n.svals)
    m.tag = n.tag
    return m, inputs


def _probe(template, kids, ty, tag, state=False):
    n = _probe_node(template, kids, ty, tag)
    return _stateify_root(n) if state else n


def keep_lazy_defer(g, index, module=False, state=False):
    """A failing argument deferred through a user `Wrap(a, b)` operator.

    Alternates strict evaluation (which forces `b`) and KeepLazy receiver
    function application `(Wrap([k \\in {1, 2} |-> k], Bad))[1]` (which must not
    force `b`), with repeated calls exercising definition memoization. The
    strict control for `Cardinality([Int -> {1, 2}])` and the outlined
    recursive receiver `(R(7))["b"]` cover the post-367 totality/KeepLazy
    classes without vacuous singleton-range cardinalities.
    """
    name = KEEP_LAZY_VARIANTS[index % len(KEEP_LAZY_VARIANTS)]
    tag = "keep_lazy_defer:" + name
    r = g.rng

    def done(node):
        return _stateify_root(node) if state else node
    n1 = _literal("1", INT(1))
    n2 = _literal("2", INT(2))
    nk = _literal(str(r.choice([5, 6, 7, 8])), INT(8))
    div0 = _literal("1 \\div 0", INT(None), lit=False)
    oob = _literal("<<>>[1]", INT(None), lit=False)
    cmp_bad = _literal('1 = "a"', BOOL, lit=False)
    card = _literal("Cardinality([Int -> {1, 2}])", INT(None), lit=False)
    fn12 = Node(P("[k \\in {1, 2} |-> k]"), [], ("fcn", INT(2), INT(2), 2), lit=True)
    partial = Node(P("[k \\in {1, 2} |-> CASE k = 1 -> 10]"), [], ("fcn", INT(2), INT(10), 2), lit=False)
    if name == "memo_repeated":
        template = ("(LET Wrap(a, b) == [i \\in {1, 2} |-> IF i = 1 THEN a ELSE b] "
                    "F == Wrap($0$, $1$) G == Wrap($2$, $3$) IN "
                    "F[1] + F[1] + G[1] + G[1])")
        return done(_probe_node(template, [n1, div0, n2, oob], INT(None), tag))
    if name == "rec_receiver":
        n7 = _literal("7", INT(7), lit=True)
        if module:
            return done(_probe_node("(R($0$))[\"b\"]", [n7], INT(42), tag))
        template = ("(LET RECURSIVE R(_) R(n) == IF n = 0 THEN "
                    "[a |-> [i \\in {1, 2} |-> IF i = 1 THEN 1 ELSE 1 \\div 0], b |-> 42] "
                    "ELSE R(n - 1) IN (R($0$))[\"b\"])")
        return done(_probe_node(template, [n7], INT(42), tag))
    strict = name == "lazy_fn_both"
    prefix = "" if module else KEEP_LAZY_LET + (" Strict(f) == (f = f)" if strict else "") + " IN "
    suffix = "" if module else ")"
    z = _literal("0", INT(1))
    if name == "div_receiver":
        body, kids, ty = "(LET z == $2$ IN (Wrap($0$, $1$))[1])", [fn12, div0, z], fn12.ty
    elif name == "div_strict":
        body, kids, ty = "(LET z == $2$ IN Wrap($0$, $1$))", [n1, div0, z], ("fcn", INT(2), INT(2), 2)
    elif name == "oob_receiver":
        body, kids, ty = "(LET z == $2$ IN (Wrap($0$, $1$))[1])", [nk, oob, z], INT(8)
    elif name == "oob_strict":
        body, kids, ty = "(LET z == $2$ IN Wrap($0$, $1$))", [nk, oob, z], ("fcn", INT(2), INT(2), 2)
    elif name == "cmp_receiver":
        body, kids, ty = "(LET z == $2$ IN (Wrap($0$, $1$))[1])", [nk, cmp_bad, z], INT(8)
    elif name == "cmp_strict":
        body, kids, ty = "(LET z == $2$ IN Wrap($0$, $1$))", [nk, cmp_bad, z], ("fcn", INT(2), INT(2), 2)
    elif name == "card_receiver":
        body, kids, ty = "(LET z == $2$ IN (Wrap($0$, $1$))[1])", [nk, card, z], INT(8)
    elif name == "card_strict":
        body, kids, ty = "(LET z == $2$ IN Wrap($0$, $1$))", [n1, card, z], ("fcn", INT(2), INT(2), 2)
    else:  # lazy_fn_both
        body = "((Wrap($0$, $1$))[1] + (IF Strict(Wrap($2$, $3$)) THEN 1 ELSE 0))"
        kids, ty = [nk, partial, nk, partial], INT(9)
    return done(_probe_node(prefix + body + suffix, kids, ty, tag))


def totality_hoist(g, index, state=False):
    """Empty/non-enumerable bound mixing, partial filter predicates, and
    loop-hoisting/short-circuit landmines.

    With `state=True`, finite safe leaf operands become inputs of a probe spec
    and are replaced by state-variable references; otherwise they keep
    `lit=True` so the expression lifter can bind them as state variables.
    """
    name = TOTALITY_VARIANTS[index % len(TOTALITY_VARIANTS)]
    tag = "totality_and_hoist:" + name
    r = g.rng

    def empty():
        return _literal(r.choice(["{}", "{1} \\ {1}", "(1..0)"]), ("set", INT(1), 0), lit=True)

    if name == "empty_first_div":
        inf = _literal("[Int -> {1}]", ("set", ("fcn", INT(), INT(1), 0), 0), lit=False)
        return _probe(r"(\A x \in $0$, y \in $1$ : x = y)", [empty(), inf], BOOL, tag, state)
    if name == "empty_second_div":
        inf = _literal("[Int -> {1}]", ("set", ("fcn", INT(), INT(1), 0), 0), lit=False)
        return _probe(r"(\A x \in $0$, y \in $1$ : x = y)", [inf, empty()], BOOL, tag, state)
    if name == "empty_bounds_mixed":
        cross = _literal("({1} \\X [Int -> {1}])", ("set", ("tup", (INT(1), ("fcn", INT(), INT(1), 0))), 0), lit=False)
        rec = _literal("[a : {1}, b : [Int -> {1}]]",
                       ("set", ("rec", (("a", INT(1)), ("b", ("fcn", INT(), INT(1), 0)))), 0), lit=False)
        nat = _literal("[Nat -> {0, 1}]", ("set", ("fcn", INT(), INT(1), 0), 0), lit=False)
        kids = [empty(), cross, empty(), rec, nat]
        template = (r"((\A x \in $0$, y \in $1$ : x = y) /\ "
                    r"(\A x \in $2$, y \in $3$ : x = y) /\ "
                    r"(\E x \in 1..0, y \in $4$ : TRUE))")
        return _probe(template, kids, BOOL, tag, state)
    if name == "filter_partial":
        lo = r.choice([0, 1])
        hi = lo + 1
        kids = [_literal(str(hi), INT(2), lit=True),
                _literal(f"{lo}..{hi}", ("set", INT(2), 2), lit=True),
                _literal(str(lo), INT(2), lit=True)]
        template = r"($0$ \in {y \in $1$ : (y = $0$) \/ (10 \div (y - $2$) = 0)})"
        return _probe(template, kids, BOOL, tag, state)
    if name == "filter_nonbool":
        lo = r.choice([0, 1])
        hi = lo + 1
        kids = [_literal(str(hi), INT(2), lit=True),
                _literal(f"{lo}..{hi}", ("set", INT(2), 2), lit=True),
                _literal("1 + 1", INT(2), lit=False)]
        template = r"($0$ \in {y \in $1$ : IF y = $0$ THEN TRUE ELSE $2$})"
        return _probe(template, kids, BOOL, tag, state)
    if name == "sibling_hoist":
        zval = r.choice([0, 1, 2])
        kids = [_literal(str(zval), INT(2), lit=True), _literal("10 \\div x", INT(None), lit=False)]
        template = r"(LET z == $0$ IN (\E x \in {0} : ($1$) + (IF z = 0 THEN 0 ELSE 1) = 0))"
        return _probe(template, kids, BOOL, tag, state)
    if name == "choose_hoist":
        kids = [_literal("0", INT(2), lit=True), _literal("10 \\div z", INT(None), lit=False)]
        template = r"(LET z == $0$ IN (CHOOSE x \in {1, 2} : (x = 3) /\ (\E y \in {1} : $1$ = y)) = 0)"
        return _probe(template, kids, BOOL, tag, state)
    if name == "def_sid_shortcircuit":
        kids = [_literal("0", INT(2), lit=True), _literal("10 \\div v", INT(None), lit=False)]
        template = r"(LET v == $0$ Helper == $1$ IN (v = 0) \/ (Helper > 1))"
        return _probe(template, kids, BOOL, tag, state)
    if name == "filter_lazy":
        kids = [_literal(str(r.randint(2, 4)), INT(4), lit=True)]
        template = r"($0$ \in {y \in Nat : (y = $0$) \/ (10 \div (y - 1) = 0)})"
        return _probe(template, kids, BOOL, tag, state)
    raise ValueError(name)


def value_parity(g, index, state=False):
    """Reflexive container equality, subset/interval bounds, unselected
    fields/components, and conditional EXCEPT totality probes (#700-#722)."""
    name = VALUE_PARITY_VARIANTS[index % len(VALUE_PARITY_VARIANTS)]
    tag = "value_parity:" + name
    r = g.rng
    if name == "reflexive_rec_tuple":
        seq = _literal(r.choice(["<<1>>", "<<2>>"]), ("seq", INT(2), 2), lit=True)
        template = ("(LET RECURSIVE R(_, _) R(v, S) == IF S = {} THEN v ELSE R(v, S \\ {CHOOSE y \\in S : TRUE}) IN "
                    "(LET F == [i \\in {1} |-> $0$[2]] IN R(<<TRUE>>, {{<<F>>}})[1]))")
        return _probe(template, [seq], BOOL, tag, state)
    if name == "reflexive_let_tuple":
        seq = _literal(r.choice(["<<1>>", "<<2>>"]), ("seq", INT(2), 2), lit=True)
        template = ("(LET F == [i \\in {1} |-> $0$[2]] IN "
                    "(LET t == <<F>> IN IF t = t THEN <<TRUE>> ELSE <<FALSE>>)[1])")
        return _probe(template, [seq], BOOL, tag, state)
    if name == "subset_interval_huge":
        lo = r.choice([0, 1])
        neg = r.choice([-1, 0])
        kids = [_literal(str(lo), INT(2), lit=True),
                _literal(str(INT_MAX), INT(INT_MAX), lit=True),
                _literal(f"({neg})" if neg < 0 else "0", INT(2), lit=True),
                _literal(str(INT_MAX), INT(INT_MAX), lit=True)]
        template = r"(($0$..$1$) \subseteq ($2$..$3$))"
        return _probe(template, kids, BOOL, tag, state)
    if name == "subset_partial_filter":
        m = r.randint(1, 3)
        kids = [_literal(f"{{{m}}}", ("set", INT(4), 1), lit=True),
                _literal("0", INT(2), lit=True),
                _literal("{}", ("set", INT(2), 0), lit=True)]
        template = r"((SUBSET {k \in SUBSET $0$ : IF k = {} THEN TRUE ELSE 1 \div $1$ = 0}) \subseteq (SUBSET $2$))"
        return _probe(template, kids, BOOL, tag, state)
    if name in ("lazy_fcn_field", "lazy_fcn_field_total"):
        pool = r.choice(['{"a", "b"}', '{"b", "c"}'])
        kids = [_literal(pool, ("set", STR, 2), lit=True)]
        else_value = "<<0>>" if name.endswith("_total") else "1 \\div 0"
        template = (r'((([k \in $0$ |-> IF k = "b" THEN <<42>> ELSE ' + else_value
                    + r']).b)[1] = 42)')
        return _probe(template, kids, BOOL, tag, state)
    if name == "record_unselected_field":
        kids = [_literal(str(r.randint(1, 4)), INT(4), lit=True)]
        template = r'([a |-> {$0$, "s"}, b |-> 42]).b'
        return _probe(template, kids, INT(42), tag, state)
    if name == "seq_non_set":
        kids = [_literal("42", INT(42), lit=True)]
        return _probe(r"(<<>> \in Seq($0$))", kids, BOOL, tag, state)
    if name == "record_set_non_set":
        kids = [_literal("42", INT(42), lit=True)]
        return _probe(r"([a |-> 1] \in [z : $0$])", kids, BOOL, tag, state)
    if name == "multi_use_let_shortcircuit":
        kids = [_literal("0", INT(2), lit=True)]
        template = r"(LET v == $0$ IN LET L == 10 \div v IN (v = 0) \/ (L + L > 0))"
        return _probe(template, kids, BOOL, tag, state)
    if name == "conditional_except_absent":
        kids = [_literal("0", INT(2), lit=True)]
        template = r"(LET Bad == <<1 \div $0$>> IN [<<>> EXCEPT ![1] = Bad[1]] = <<>>)"
        return _probe(template, kids, BOOL, tag, state)
    raise ValueError(name)


def max_ty(tys, req):
    """A bounded type covering all `tys` (within request `req`)."""
    t0 = tys[0]
    if any(base(t) != base(t0) for t in tys):
        return req
    k = t0[0]
    if k == "int":
        bs = [t[1] for t in tys]
        return INT(None if None in bs else max(bs))
    if k in ("set", "seq", "bag"):
        return (k, max_ty([t[1] for t in tys], req[1] if req[0] == k else t0[1]), max(t[2] for t in tys))
    if k == "fcn":
        return (k, max_ty([t[1] for t in tys], t0[1]), max_ty([t[2] for t in tys], t0[2]), max(t[3] for t in tys))
    return t0
