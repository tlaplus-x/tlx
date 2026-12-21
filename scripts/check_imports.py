#!/usr/bin/env python3
"""Import direction under `scripts/`: no cycle outside a declared cluster.

HARNESS-03: reusable domain libraries stay independent of command entrypoints
and test modules, because an import back into an executed entrypoint creates
cycles, duplicate module identities (`scripts/bench.py` publishes itself under
its import name for exactly that reason) and hidden global state, while an
import of a test module reverses the production/test direction the audit
(`benchmarking.bench_suite.commit_range` importing a policy from `test_no_task_ids`) found.

Two rules, both read from the whole AST with function bodies included: a
deferred import inside a function is still an import edge (the
`benchmarking/commands/` passes used to reach `bench.py`'s shared helpers that
way, which is why the check reads function bodies), so a module that hides its
back-edge in a function must be refused like any other.

1. A non-test module does not import a test module.
2. The import graph has no cycle outside `ACCEPTED_CYCLES`.

Rule 2 answers a literal "a library must not import its CLI" without having to
decide which of the ~190 modules are libraries: the harm HARNESS-03 names
happens only when the import is returned, and a returned import is a cycle. An
import of an entrypoint that nothing returns is a plain downward edge and stays
allowed, which is what lets `tlc` be read as a library by the passes that need
its parser.

`ACCEPTED_CYCLES` declares each cycle that exists today as one whole cluster:
the module that owns the temporary wrapper, the members, why the cycle is
tolerated and what ends it. Accepting a cluster as a whole is deliberate -- a
module that joins one (a new back-edge into `bench.py`) changes its member set
and fails, so the declaration cannot silently shelter the next wrapper -- and a
cluster that no longer cycles is a stale entry that also fails. The table is
empty today: every import cycle has been removed, including the phase
protocol, the pure modelcheck manifest and the external-fetch library. The
declaration and validation machinery stays so a reintroduced cycle is refused
immediately and the synthetic refusal fixtures keep exercising stale entries
and the `max_lines` ratchet.

Each cluster also declares `max_lines`, the sum of its members' physical line
counts (a trailing line without a newline included, so every line a reader sees
is charged). The ceiling is a ratchet, not a target: it sits a little above
today's count so an edit that grows the temporary wrapper past its reviewed size
is refused instead of passing unnoticed. The table itself is validated, so a
cluster declared without a `max_lines`, or with a value that is not a positive
int, fails even before its size is measured.
"""
import argparse
import ast
import sys
from pathlib import Path

from harness.git import run as run_git

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = "scripts"

#: The cyclic import clusters under `scripts/` that exist today: none. See the
#: module docstring; the table and its `max_lines` ratchet stay testable.
ACCEPTED_CYCLES = ()


def module_name(name):
    """The name `scripts/<name>` is imported under, or None when it is not a module."""
    path = Path(name)
    if path.suffix != ".py":
        return None
    parts = list(path.with_suffix("").parts)
    if parts and parts[0] == PACKAGE:
        parts = parts[1:]
    if not parts or parts[-1] == "__main__":
        return None
    if parts[-1] == "__init__":
        parts = parts[:-1]
    return ".".join(parts) if parts else None


def imported_names(tree, package=""):
    """Every module a source imports as `(resolved name, line)`, function bodies included.

    A relative import (`node.level > 0`) resolves against the importing module's
    `package`: `from . import b` and `from .b import x` in package `pkg` name
    `pkg.b` (and `pkg.b.x`), the same names an absolute import would write. The
    resolver is shared with `verify.py`'s old-revision overlay closure.
    """
    found = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            found += [(alias.name, node.lineno) for alias in node.names]
        elif isinstance(node, ast.ImportFrom):
            module = node.module or ""
            if node.level:
                parts = package.split(".") if package else []
                depth = node.level - 1
                base = parts[:len(parts) - depth] if depth <= len(parts) else []
                if module:
                    module = ".".join(base + [module])
                    found.append((module, node.lineno))
                else:
                    module = ".".join(base)
            elif module:
                found.append((module, node.lineno))
            if not module:
                continue
            for alias in node.names:
                found.append((module + "." + alias.name, node.lineno))  # `from pkg import mod`
    return found


def module_imports(path, package=""):
    """Every module name the Python source at `path` imports, for an overlay closure."""
    tree = ast.parse(Path(path).read_text(errors="replace"))
    return {name for name, _ in imported_names(tree, package)}


def resolve(name, known):
    """The longest module prefix of `name` that exists, or None."""
    parts = name.split(".")
    while parts:
        candidate = ".".join(parts)
        if candidate in known:
            return candidate
        parts.pop()
    return None


def modules(names, read):
    """`{module name: (path, source)}` for every Python module in `names`."""
    known = {}
    for name in sorted(names):
        dotted = module_name(name)
        if dotted is None:
            continue
        try:
            known[dotted] = (name, read(name))
        except (UnicodeDecodeError, FileNotFoundError, KeyError):
            continue
    return known


def program(tree):
    """Whether a source is written to be executed as a program."""
    return any(isinstance(node, ast.If) and "__main__" in ast.dump(node.test) for node in tree.body)


def graph(sources):
    """`{module: {imported module: line}}` and `{module: is a program}`, tests included."""
    edges, programs = {}, set()
    for name, (_, text) in sources.items():
        try:
            tree = ast.parse(text)
        except SyntaxError:
            continue
        if program(tree):
            programs.add(name)
        out = edges.setdefault(name, {})
        package = name if Path(sources[name][0]).name == "__init__.py" else name.rpartition(".")[0]
        for written, lineno in imported_names(tree, package):
            target = resolve(written, sources)
            if target is not None and target != name:
                out.setdefault(target, lineno)
    return edges, programs


def certificates(edges):
    """The strongly connected components with more than one module (Tarjan)."""
    index, low, stack, on_stack, components, counter = {}, {}, [], set(), [], [0]

    def visit(node):
        index[node] = low[node] = counter[0]
        counter[0] += 1
        stack.append(node)
        on_stack.add(node)
        for neighbour in sorted(edges.get(node, ())):
            if neighbour not in index:
                visit(neighbour)
                low[node] = min(low[node], low[neighbour])
            elif neighbour in on_stack:
                low[node] = min(low[node], index[neighbour])
        if low[node] == index[node]:
            component = []
            while True:
                member = stack.pop()
                on_stack.discard(member)
                component.append(member)
                if member == node:
                    break
            if len(component) > 1:
                components.append(frozenset(component))

    for node in sorted(edges):
        if node not in index:
            visit(node)
    return components


def cycle_through(edges, importer, target):
    """A shortest path `target -> ... -> importer`, or `target` alone when there is none."""
    seen, queue = {target: None}, [target]
    while queue:
        node = queue.pop(0)
        for neighbour in sorted(edges.get(node, ())):
            if neighbour in seen:
                continue
            seen[neighbour] = node
            if neighbour == importer:
                path, walk = [], importer
                while walk is not None:
                    path.append(walk)
                    walk = seen[walk]
                return list(reversed(path))
            queue.append(neighbour)
    return [target]


def physical_lines(text):
    """Physical lines in `text`, counting a final line that lacks its newline.

    `wc -l` counts newline terminators only, so it is one short on a file that
    ends mid-line; the ratchet charges for every line a reader sees. The tree's
    files end in a newline, where the two counts agree.
    """
    return len(text.splitlines())


def positive_int(value):
    """Whether `value` is a positive int; `bool` is not a line count here."""
    return isinstance(value, int) and not isinstance(value, bool) and value > 0


def problems_in(sources, accepted=None):
    """The two rules' problems in one module set, one line each.

    `accepted` defaults to the current `ACCEPTED_CYCLES` table; tests pass a
    synthetic table directly or patch the module attribute."""
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 4 * len(sources) + 100))  # certificates() recurses
    edges, programs = graph(sources)
    path_of = {name: path for name, (path, _) in sources.items()}
    problems = []
    for importer in sorted(edges):
        for target, lineno in sorted(edges[importer].items(), key=lambda item: item[1]):
            if Path(path_of[target]).name.startswith("test_") and \
                    not Path(path_of[importer]).name.startswith("test_"):
                problems.append(
                    f"{path_of[importer]}:{lineno}: {importer} imports the test module {target};"
                    " production must not depend on a test module (HARNESS-03) -- the policy or"
                    " helper it needs belongs to a library, not to a test")
    accepted_cycles = ACCEPTED_CYCLES if accepted is None else accepted
    declared = [set(cycle["members"]) for cycle in accepted_cycles]
    used = set()
    for component in sorted(certificates(edges), key=sorted):
        for index, members in enumerate(declared):
            if members == set(component):
                used.add(index)
                break
        else:
            # Report the edge the cycle returns on: the import of the module that
            # is itself a program, so the message names the entrypoint involved.
            candidates = sorted((importer, target, line) for importer in component
                                for target, line in edges[importer].items() if target in component)
            importer, target, lineno = next(
                (edge for edge in candidates if edge[1] in programs), candidates[0])
            shown = " -> ".join([importer, *cycle_through(edges, importer, target)])
            problems.append(
                f"{path_of[importer]}:{lineno}: {importer} imports {target}, closing the undeclared"
                f" import cycle {shown} (members: {', '.join(sorted(component))}); a cycle is a"
                " returned import, i.e. a library importing its command entrypoint (HARNESS-03: a"
                " returned import is a second module identity) -- break one of the imports, or"
                " declare the cluster with its owner and what ends it in scripts/check_imports.py"
                " ACCEPTED_CYCLES")
    for index, cycle in enumerate(accepted_cycles):
        if index in used or not set(cycle["members"]) & set(sources):
            # A tree that does not hold the cluster at all -- a fixture
            # checkout, a sparse export -- says nothing about it: those modules
            # are absent, not uncoupled.
            continue
        problems.append(
            f"scripts/check_imports.py: stale cycle declaration for {cycle['owner']}:"
            f" {', '.join(sorted(cycle['members']))} is no longer one import cycle, so delete"
            " the declaration (it excuses a wrapper that is gone)")
    for cycle in accepted_cycles:
        owner, members = cycle["owner"], cycle["members"]
        if "max_lines" not in cycle:
            problems.append(
                f"scripts/check_imports.py: ACCEPTED_CYCLES cluster for {owner} declares no"
                " max_lines; add the cluster's physical line ceiling (a small headroom over"
                " today's summed member count) beside its members (HARNESS-03)")
            continue
        if not positive_int(cycle["max_lines"]):
            problems.append(
                f"scripts/check_imports.py: ACCEPTED_CYCLES cluster for {owner} has invalid"
                f" max_lines {cycle['max_lines']!r}; it must be a positive int of physical lines"
                " (HARNESS-03)")
            continue
        if not set(members) <= set(sources):
            # A partial tree -- a fixture checkout, a sparse export -- does not
            # hold the whole cluster, so summing what it has would measure a
            # different cluster. The stale check above owns that tree's case.
            continue
        measured = sum(physical_lines(sources[member][1]) for member in members)
        if measured > cycle["max_lines"]:
            problems.append(
                f"scripts/check_imports.py: ACCEPTED_CYCLES cluster for {owner} exceeds max_lines:"
                f" members {', '.join(sorted(members))} measure {measured} physical lines, over"
                f" the {cycle['max_lines']} ceiling; split the cluster or land the refactor that"
                " ends it before raising the ratchet (HARNESS-03)")
    return problems


def check(root=ROOT, staged=False):
    """The rules' problems in the `scripts/` tree at `root`, one line each."""
    listing = run_git("ls-files", "-z", "--", PACKAGE, cwd=root, text=False, check=True).stdout
    names = [name for name in (part.decode() for part in listing.split(b"\0")) if name and name.endswith(".py")]
    if staged:
        from knobs_check import index_texts
        texts = index_texts(root, names)
        read = texts.__getitem__
    else:
        read = lambda name: (Path(root) / name).read_text()  # noqa: E731
    return problems_in(modules(names, read))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--staged", action="store_true", help="check the exact Git index")
    ap.add_argument("--root", default=str(ROOT), help="repository root (the tests point it at a fixture)")
    args = ap.parse_args()
    problems = check(root=Path(args.root), staged=args.staged)
    print("\n".join(problems) if problems else
          "imports: no cycle outside the declared clusters, no production module imports a test")
    return bool(problems)


if __name__ == "__main__":
    raise SystemExit(main())
