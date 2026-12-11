"""Deterministic semantic probes and the D-31 classifier.

Three families share a fixed quota, independent of the random typed
productions and never filtered by the expected outcome: heterogeneous kind
comparisons, set literals that hold infinite-domain functions (#473), and
nested folds whose innermost step fails (#467). The classifier recognizes the
documented TLC function-comparison defect.
"""
import re

from .constants import INT_MAX
from .exprtypes import BOOL, INT, MV, STR, base
from .node import Node, P

# A deterministic quota, independent of the random typed productions. Keep the
# individual nodes structured so the existing lifter and shrinker can operate.
HETERO_EVERY = 4
# The other two probe families take their own slots of the same index stream, so
# a bounded campaign reaches every family without changing the ordinary flow.
INFINITE_EVERY = 12
INFINITE_OFFSET = 5
POISON_EVERY = 12
POISON_OFFSET = 7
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
    "heterogeneous-function-comparison-defect": "D-31 (extends D-18): TLC rejects comparisons between function representations or unequal function domains",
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
    ints = [_fn_construct("Int", "1"), _fn_construct("Int", "2")]
    nats = [_fn_construct("Nat", "1"), _fn_construct("STRING", '"a"')]
    atoms = [Node(P("1"), [], INT(1)), Node(P('"a"'), [], STR), Node(P("TRUE"), [], BOOL)]
    mv = _elements(g, [Node(P("m1"), [], MV)])
    pair = _elements(g, ints, INFINITE_FN)
    nat_pair = _elements(g, nats, INFINITE_FN)
    union_rhs = Node(P("(", 0, " \\cup ", 1, ")"), [mv, pair], ("set", MIXED, 3))
    union_lhs = Node(P("(", 0, " \\cup ", 1, ")"), [pair, mv], ("set", MIXED, 3))
    wide = Node(P("{1..2147483647, 0..2147483647}"), [], ("set", INT(INT_MAX), 2))
    variants = (
        ("is_finite_set_int_fn", lambda: Node(P("IsFiniteSet(", 0, ")"), [pair], BOOL)),
        ("is_finite_set_nat_fn", lambda: Node(P("IsFiniteSet(", 0, ")"), [nat_pair], BOOL)),
        ("is_finite_set_atoms", lambda: Node(P("IsFiniteSet(", 0, ")"), [_elements(g, atoms)], BOOL)),
        ("is_finite_set_union_rhs", lambda: Node(P("IsFiniteSet(", 0, ")"), [union_rhs], BOOL)),
        ("is_finite_set_union_lhs", lambda: Node(P("IsFiniteSet(", 0, ")"), [union_lhs], BOOL)),
        ("is_finite_set_wide_intervals", lambda: Node(P("IsFiniteSet(", 0, ")"), [wide], BOOL)),
        ("is_finite_set_cross_empty", lambda: Node(P("IsFiniteSet(", 0, " \\X {})"), [pair], BOOL)),
        ("member_union_lhs", lambda: Node(P("m1 \\in ", 0), [union_lhs], BOOL)),
        ("cardinality_int_fn", lambda: Node(P("Cardinality(", 0, ")"), [pair], INT(2))),
        ("tostring_int_fn", lambda: Node(P("ToString(", 0, ")"), [pair], STR)),
    )
    name, make = variants[index % len(variants)]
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
    e.tag = "nested_poisoned_fold:" + form
    return e, {}


def mixed_collection(n):
    t = n.get("t", [])
    return (len(t) > 1 and t[0] == "set" and tuple(t[1]) == ("mixed",)
            or any(mixed_collection(k) for k in n.get("k", [])))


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
    """Require function-only operands and TLC's comparison diagnostic."""
    return ("rec" in kinds and len(set(kinds)) >= 2 and set(kinds) <= {"rec", "tup", "seq", "fcn"}
            and bool(re.search(r"Attempted to (?:compare|check equality of)", diagnostic)))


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
