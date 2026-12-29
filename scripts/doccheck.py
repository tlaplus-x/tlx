#!/usr/bin/env python3
"""Check tlx docs: links, § references, TLX_* names, file paths, stale terms.

Usage (from the repository root): python3 scripts/doccheck.py [ROOT] [--require-examples]

Checks README, AGENTS, CONTRIBUTING, docs, tracked skills, proofs, and public bench
Markdown, including proof-family README presence and certificate/rule doc inventories.
By default missing example-parsing prerequisites are reported as skips; --require-examples
rejects them. Example validation is parse-only, never model execution.
Process documents live in the untracked work/ directory and are not checked; § references to them
(architecture-review.md, code-health.md, plan.md) are skipped.
A code line containing the marker `doccheck: ignore` is skipped (fixture paths a test writes into a temporary repository).
AGENTS.md and the current benchmark inputs and evidence are public. Local development
configuration and archived process documents are excluded from the published tree.
An absent document is named and skipped; a link to a missing file is always broken.
Exit status: 0 for "0 problems", 1 when any problem is reported.
"""
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

from harness.git import run as run_git

#: Documents a checkout of this tree is expected to carry; each is checked when
#: it is here. Partial checkouts report missing documents explicitly.
PUBLISHED_DOCS = ('README.md', 'AGENTS.md')

#: Process documents live in the untracked work/ directory (not checked).
WORK_DOCS = ('plan.md', 'architecture-review.md', 'code-health.md')
IGNORE_MARK = 'doccheck: ' + 'ignore'

NUM_HEAD = re.compile(r'^(#{1,6})\s+(?:[A-Z]{1,3}\s*)?§?(\d+(?:\.\d+)*)(?:[.\s:：、）)]|$)')
CODEREF = re.compile(r'((?:docs/)?(?:notes/)?[A-Za-z0-9_-]+\.md)\s?§\s?(\d+(?:\.\d+)*)((?:\s?(?:[–-]|,\s?§)\s?\d+(?:\.\d+)*)*)')
LINK = re.compile(r'\[[^\]]*\]\(([^)\s]+)\)')
DOCPATH = re.compile(r'(?<![\w/])(docs/[A-Za-z0-9_./-]+?\.(?:md|py|json))')
STALE = (r'behavior_graph|BehaviorGraph|TLX_LIVE_REEXPLORE|NO_INIT_IN_CONSTRAINT|set_unreduced|DumpModel|LiveErrors|IrModel'
         r'|tree-walk|树遍历|Lowerer::new\b|check_graph|record_graph|live_edges|(?<![\w-])-ir\b|exec/eval\.rs'
         r'|Exec::for_region|TLX_IR_CLOSURES|tlx_fingerprint|TLX_MEMO\b|TLX_IR_INTERP|TLX_MIXED_LOOPS|TLX_MIXED_MEMO|TLX_NO_REGIONS')

#: ABI names used when a minimal synthetic checkout carries no ABI source.
DEFAULT_ABI = frozenset({
    'TLX_OK', 'TLX_OK_EMITTED', 'TLX_ERR', 'TLX_STOP', 'TLX_MISS',
    'TLX_UNSUPPORTED', 'TLX_ABI_VERSION',
})
ABI_SOURCES = (
    'crates/tlx-native/src/tlx_abi.h',
    'crates/tlx-native/include/tlx_abi.h',
    # The generated C defines TLX_UNSUPPORTED beside the included ABI header.
    'crates/tlx-compile/src/cgen/mod.rs',
)
ABI_DEFINE = re.compile(r'#\s*define\s+(TLX_[A-Z0-9_]+)\b(?!\()')


def prose_lines(text):
    """Preserve source line numbers outside CommonMark backtick/tilde fences."""
    fence = None
    for number, line in enumerate(text.splitlines(), 1):
        if fence:
            if re.match(r'^ {0,3}' + re.escape(fence[0]) + '{' + str(len(fence)) + r',}\s*$', line):
                fence = None
            continue
        match = re.match(r'^ {0,3}(`{3,}|~{3,})(.*)$', line)
        if match and (match[1][0] == '~' or '`' not in match[2]):
            fence = match[1]
            continue
        yield number, line


def sections(root, path, cache):
    if path in cache:
        return cache[path]
    secs = set()
    try:
        text = (root / path).read_text(encoding='utf-8')
    except OSError:
        return None
    for _, line in prose_lines(text):
        m = NUM_HEAD.match(line)
        if m:
            secs.add(m.group(2))
        m2 = re.match(r'^#{1,6}\s+(\d+)-(\d+)\.', line)
        if m2:
            for k in range(int(m2.group(1)), int(m2.group(2)) + 1):
                secs.add(str(k))
    cache[path] = secs
    return secs


def anchors(root, path):
    text = (root / path).read_text(encoding='utf-8')
    out = set()
    for _, line in prose_lines(text):
        out.update(re.findall(r'<a\s+(?:id|name)=["\']([^"\']+)["\']', line, re.I))
        m = re.match(r'^#{1,6}\s+(.*)$', line)
        if m:
            h = re.sub(r'\s+#+\s*$', '', m.group(1)).strip().lower()
            h = re.sub(r'[^\w\- ]', '', h).replace(' ', '-')
            unique, suffix = h, 0
            while unique in out:
                suffix += 1
                unique = f'{h}-{suffix}'
            out.add(unique)
    return out


def current_docs(root):
    out = [p for p in PUBLISHED_DOCS if (root / p).is_file()]
    for name in ('CONTRIBUTING.md', 'SECURITY.md'):
        if (root / name).is_file():
            out.append(name)
    out.extend(sorted(p.relative_to(root).as_posix() for p in (root / 'docs').glob('**/*.md')))
    tracked = run_git('ls-files', '-z', '--', '.agents/skills', 'bench', 'proofs', cwd=root, text=True)
    # Standalone source archives have no index; check all their Markdown instead.
    if tracked.returncode == 0:
        extra = tracked.stdout.split('\0')
    else:
        extra = [p.relative_to(root).as_posix()
                 for pat in ('.agents/skills/**/*.md', 'bench/**/*.md', 'proofs/**/*.md')
                 for p in root.glob(pat)]
    out.extend(sorted(p for p in extra if p.endswith('.md') and (root / p).is_file()))
    return out


def doc_names(root):
    names = {}
    for path in sorted((root / 'docs').glob('**/*.md')):
        rel = path.relative_to(root).as_posix()
        names.setdefault(path.name, []).append(rel)
    return names


def resolve_doc(root, name, ctx, names):
    if name.startswith('docs/'):
        return name if (root / name).exists() else None
    p = os.path.normpath(os.path.join(os.path.dirname(ctx), name))
    if (root / p).exists():
        return p
    if (root / 'docs' / name).exists():
        return os.path.join('docs', name)
    candidates = names.get(os.path.basename(name), [])
    return sorted(candidates)[0] if candidates else None


def section_stems(root):
    docs = root / 'docs'
    if not docs.is_dir():
        return []
    return sorted((p.stem for p in docs.glob('*.md') if p.name not in WORK_DOCS),
                  key=len, reverse=True)


def section_reference(stems):
    alternation = '|'.join(re.escape(stem) for stem in stems) if stems else r'(?!x)x'
    return re.compile(r'((?:docs/)?(?:notes/)?(?:[A-Za-z0-9_.-]+\.md|(?:' + alternation +
                      r')(?![\w.-])))?\s?(?:的\s?)?§\s?(\d+(?:\.\d+)*)'
                      r'((?:\s?(?:[–/-]|[、,，和与]\s?§)\s?§?\s?\d+(?:\.\d+)*)*)')


def check_doc(path, root, state, links_only=False):
    problems = state['problems']
    text = (root / path).read_text(encoding='utf-8', errors='replace')
    own = sections(root, path, state['sections'])
    for ln, line in prose_lines(text):
        for m in LINK.finditer(line):
            t = m.group(1)
            if re.match(r'^[a-z]+://', t) or t.startswith('mailto:'):
                continue
            f, _, anc = t.partition('#')
            tgt = path if not f else os.path.normpath(os.path.join(os.path.dirname(path), f))
            if not (root / tgt).exists():
                problems.append(f'{path}:{ln}: broken link {t}')
            elif anc and tgt.endswith('.md') and anc not in anchors(root, tgt):
                problems.append(f'{path}:{ln}: missing anchor {t}')
        if links_only:
            continue
        for m in state['secref'].finditer(line):
            doc = m.group(1)
            nums = [m.group(2)] + re.findall(r'\d+(?:\.\d+)*', m.group(3) or '')
            if doc:
                if os.path.basename(doc) in WORK_DOCS:
                    continue
                if not doc.endswith('.md'):
                    doc += '.md'
                tgt = resolve_doc(root, doc, path, state['docnames'])
                if tgt is None:
                    problems.append(f'{path}:{ln}: § ref to unknown doc {doc}')
                    continue
                secs = sections(root, tgt, state['sections'])
            else:
                tgt, secs = path, own
            for n in nums:
                if n not in secs:
                    problems.append(f'{path}:{ln}: {os.path.basename(tgt)} has no §{n}  [{line.strip()[:100]}]')
        for m in DOCPATH.finditer(line):
            if not (root / m.group(1)).exists():
                problems.append(f'{path}:{ln}: missing path {m.group(1)}')


def check_standards(root, problems):
    """The stable rule catalog is an ordered bijection between index and bodies."""
    path = 'docs/development-standards.md'
    expected = [f'{area}-{n:02}' for area, count in
                [('CODE', 24), ('DOC', 12), ('HARNESS', 22), ('ARCH', 10)]
                for n in range(1, count + 1)]

    def fail(detail):
        problems.append(f'{path}: standards schema: {detail}')

    if not (root / path).is_file():
        fail('missing standard')
        return None
    text = '\n'.join(line for _, line in prose_lines((root / path).read_text(encoding='utf-8')))
    headings = list(re.finditer(r'^### ([A-Z]+-\d+)\s*$', text, re.M))
    ids = [m[1] for m in headings]
    if ids != expected:
        fail('rule headings must contain all 68 unique ordered IDs')
    index_section = re.search(r'^## Rule index\s*\n(.*?)(?=^## |\Z)', text, re.M | re.S)
    index = re.findall(r'^\| \[([A-Z]+-\d+)\]\(#([\w-]+)\) \| ([^|]+) \| (\w+) \|\s*$',
                       index_section[1] if index_section else '', re.M)
    if [row[0] for row in index] != expected:
        fail('index must contain all 68 unique ordered IDs')
    for rule, anchor, title, area in index:
        if anchor != rule.lower() or area != rule.split('-')[0] or not title.strip():
            fail(f'{rule}: invalid index anchor, criterion or area')
    for i, heading in enumerate(headings):
        end = headings[i + 1].start() if i + 1 < len(headings) else len(text)
        body = text[heading.end():end]
        fields = re.findall(r'^- \*\*([^*]+):\*\*([^\n]*)', body, re.M)
        if [name for name, _ in fields] != ['Rule', 'Rationale', 'Checked by', 'Example']:
            fail(f'{heading[1]}: requires exactly Rule, Rationale, Checked by, Example fields')
        elif any(not value.strip() for _, value in fields):
            fail(f'{heading[1]}: empty field')
    return f'standards schema: {len(ids)} rules checked'


def check_topic_map(root, problems):
    """Every docs/*.md file has one home in design.md's topic-ownership table (DOC-01)."""
    docs_dir = root / 'docs'
    present = sorted(p.name for p in docs_dir.glob('*.md') if p.name != 'design.md') if docs_dir.is_dir() else []
    if not present:
        return
    path = 'docs/design.md'
    design = root / path
    if not design.is_file():
        problems.append(f'{path}: missing topic-ownership table for {len(present)} docs/*.md files')
        return
    lines = design.read_text(encoding='utf-8', errors='replace').splitlines()
    start = next((i for i, line in enumerate(lines)
                  if re.search(r'where each topic is documented|topic.ownership', line, re.I)), None)
    if start is None:
        start = next((i for i in range(len(lines) - 1)
                      if re.match(r'^\s*\|', lines[i])
                      and re.match(r'^\s*\|[\s:|-]+\|\s*$', lines[i + 1])), 0)
    linked, seen = set(), False
    for line in lines[start:]:
        if line.lstrip().startswith('|'):
            seen = True
            for m in re.finditer(r'\[[^\]]*\]\(([^)\s]+)\)', line):
                target = m.group(1).split('#', 1)[0]
                if not target:
                    continue
                rel = os.path.normpath(target if target.startswith('docs/')
                                       else os.path.join('docs', target))
                if rel.startswith('docs/') and rel.count('/') == 1 and rel.endswith('.md'):
                    linked.add(os.path.basename(rel))
        elif seen:
            break
    if not seen:
        problems.append(f'{path}: missing topic-ownership table')
        return
    for name in present:
        if name not in linked:
            problems.append(f'{path}: topic-ownership table does not list docs/{name}')


def abi_names(root):
    names, found = set(), False
    for rel in ABI_SOURCES:
        path = root / rel
        if path.is_file():
            found = True
            names.update(ABI_DEFINE.findall(path.read_text(encoding='utf-8', errors='replace')))
    return names if found else set(DEFAULT_ABI)


def check_variables(root, docs, problems):
    """TLX_* names in docs come from the knob registry and the ABI definitions."""
    from knobs_check import declared_names
    registry = root / 'crates/tlx-base/src/knobs.rs'
    registered = declared_names(registry.read_text(encoding='utf-8', errors='replace')) \
        if registry.is_file() else set()
    abi = abi_names(root)
    for p in docs:
        if p.startswith(('.agents/', 'bench/')):
            continue
        text = (root / p).read_text(encoding='utf-8')
        for ln, line in enumerate(text.splitlines(), 1):
            for m in re.finditer(r'\bTLX_[A-Z0-9_]*[A-Z0-9]\b', line):
                if m.group(0) not in registered and m.group(0) not in abi:
                    problems.append(f'{p}:{ln}: unknown variable {m.group(0)}')


def check_doc_terms(root, docs, problems):
    for p in docs:
        if p.startswith(('.agents/', 'bench/')):
            continue
        text = (root / p).read_text(encoding='utf-8')
        for ln, line in enumerate(text.splitlines(), 1):
            for m in re.finditer(STALE, line):
                problems.append(f'{p}:{ln}: stale term {m.group(0)}')
    file_ref = re.compile(r'(?<![A-Za-z0-9_./-])((?:scripts|crates)/[A-Za-z0-9_./-]+?\.'
                          r'(?:py|rs|lean|h|tla|toml|sh|flags))(?![A-Za-z0-9_./-])')
    for p in docs:
        text = (root / p).read_text(encoding='utf-8')
        for ln, line in enumerate(text.splitlines(), 1):
            if IGNORE_MARK in line:
                continue
            refs = set()
            for m in re.finditer(r'`((?:crates/)?tlx-[a-z]+/(?:src|tests|community|stdlib)/'
                                 r'[A-Za-z0-9_./-]+?\.(?:rs|h|tla))', line):
                f = m.group(1)
                if not f.startswith('crates/'):
                    f = 'crates/' + f
                refs.add(f)
            for m in file_ref.finditer(line):
                if '...' not in m.group(1) and '..' not in m.group(1):
                    refs.add(m.group(1))
            for f in sorted(refs):
                if not (root / f).exists():
                    problems.append(f'{p}:{ln}: missing file {f}')


def check_code(path, root, state):
    problems = state['problems']
    text = (root / path).read_text(encoding='utf-8', errors='replace')
    for ln, line in enumerate(text.splitlines(), 1):
        if IGNORE_MARK in line:
            continue
        for m in CODEREF.finditer(line):
            if os.path.basename(m.group(1)) in WORK_DOCS or 'SKILL' in m.group(1):
                continue
            tgt = resolve_doc(root, m.group(1), os.path.join('docs', 'x.md'), state['docnames'])
            if tgt is None:
                problems.append(f'{path}:{ln}: unknown doc {m.group(1)}')
                continue
            secs = sections(root, tgt, state['sections'])
            for n in [m.group(2)] + re.findall(r'\d+(?:\.\d+)*', m.group(3) or ''):
                if n not in secs:
                    problems.append(f'{path}:{ln}: {tgt} has no §{n}')
        for m in DOCPATH.finditer(line):
            if not (root / m.group(1)).exists():
                problems.append(f'{path}:{ln}: missing path {m.group(1)}')


def check_proof_readmes(root):
    """Require README.md for every proofs/<family>/ with a TLA or Lean fixture."""
    proofs = root / 'proofs'
    if not proofs.is_dir():
        return []
    problems = []
    for family in sorted(path for path in proofs.iterdir() if path.is_dir()):
        if not any(path.is_file() and path.suffix in ('.tla', '.lean')
                   for path in family.rglob('*')):
            continue
        if not (family / 'README.md').is_file():
            problems.append(f'{family.relative_to(root).as_posix()}: missing README.md')
    return problems


def collect_code(root):
    code = set()
    for d in ('crates', 'scripts', 'tests', '.agents', 'bench', 'proofs'):
        base = root / d
        if not base.is_dir():
            continue
        for p in base.rglob('*'):
            if not p.is_file():
                continue
            rel = p.relative_to(root).as_posix()
            if rel.endswith(('.rs', '.py', '.sh', '.md', '.toml', '.h', '.flags')) \
                    and '/specs/tlc/' not in '/' + rel:
                code.add(rel)
    return code



# ---- compatibility difference table (docs/compat.md) ------------------------

ENTRY = re.compile(r'^\s*\|\s*D-(\d+)\s*\|', re.M)
REFERENCE = re.compile(r'\bD-(\d+)\b')


def compat_check(text, references=()):
    problems, seen, previous = [], set(), 0
    for match in ENTRY.finditer(text):
        number = int(match.group(1))
        line = text.count('\n', 0, match.start()) + 1
        if number in seen:
            problems.append(f'docs/compat.md:{line}: duplicate D-{number}')
        if number <= previous:
            problems.append(f'docs/compat.md:{line}: out-of-order D-{number} after D-{previous}')
        seen.add(number)
        previous = number
    for path, contents in [('docs/compat.md', text), *references]:
        for line, contents in enumerate(contents.splitlines(), 1):
            if 'doccheck: ignore' in contents:
                continue
            for match in REFERENCE.finditer(contents):
                if int(match.group(1)) not in seen:
                    problems.append(f'{path}:{line}: reference to nonexistent D-{match.group(1)}')
    return problems


def compat_problems(root, docs, code):
    compat = root / 'docs/compat.md'
    if not compat.is_file():
        return []
    references = []
    for rel in [*docs, *sorted(code)]:
        if rel == 'docs/compat.md':
            continue
        path = root / rel
        try:
            references.append((rel, path.read_text(encoding='utf-8', errors='replace')))
        except OSError:
            continue
    return compat_check(compat.read_text(encoding='utf-8'), references)


def strip_root(message, root):
    prefix = str(root) + os.sep
    return message[len(prefix):] if message.startswith(prefix) else message


def analyze(root, require_examples=False, note=lambda _: None):
    root = Path(root).resolve()
    problems = []
    docs = current_docs(root)
    state = {'problems': problems, 'docnames': doc_names(root), 'sections': {},
             'secref': section_reference(section_stems(root))}
    for p in docs:
        check_doc(p, root, state, links_only=p.startswith(('.agents/', 'bench/')))
    schema_line = check_standards(root, problems)
    if schema_line:
        note(schema_line)
    check_topic_map(root, problems)
    problems.extend(check_proof_readmes(root))
    from reduction_inventory import check as reduction_check, summary as reduction_summary
    reduction_problems, reduction_counts = reduction_check(root)
    problems.extend(reduction_problems)
    note(reduction_summary(reduction_counts))
    from unsafe_inventory import check as unsafe_check, summary as unsafe_summary
    unsafe_problems, unsafe_counts = unsafe_check(root)
    problems.extend(unsafe_problems)
    note(unsafe_summary(unsafe_counts))
    # The documented-command contract: the command examples of these documents and
    # the option tables of docs/configuration.md against the scripts' own parsers
    # (cli_contract.py; DOC-10, HARNESS-02). Its coverage is limited and reported.
    from cli_contract import check as cli_check, summary as cli_summary
    cli_problems, cli_counts = cli_check(root, docs)
    problems.extend(cli_problems)
    note(cli_summary(cli_counts))
    # CODE-22: no env::temp_dir in Rust test targets or #[cfg(test)] regions
    # outside the reviewed allowlist (tempdirs.py).
    from tempdirs import scan_rust_test_tempdirs, rust_tempdir_summary
    tempdir_problems, tempdir_counts = scan_rust_test_tempdirs(root)
    problems.extend(tempdir_problems)
    note(rust_tempdir_summary(tempdir_counts))
    check_variables(root, docs, problems)
    check_doc_terms(root, docs, problems)
    code = collect_code(root)
    for p in sorted(code):
        check_code(p, root, state)
    problems.extend(compat_problems(root, docs, code))
    from doc_tla import check_files as tla_check
    example_counts = dict(probed=False, available=False, executed=0, failed=0, skipped=0)

    def example_runner(command, **kwargs):
        probe = not example_counts['probed']
        example_counts['probed'] = True
        if not probe:
            example_counts['executed'] += 1
        try:
            result = subprocess.run(command, **kwargs)
        except (OSError, subprocess.TimeoutExpired):
            if not probe:
                example_counts['failed'] += 1
            raise
        if not probe and result.returncode:
            example_counts['failed'] += 1
        if probe:
            example_counts['available'] = result.returncode == 0
        return result

    def example_note(message):
        note(message)
        skipped = re.search(r'parsing skipped \((\d+) blocks\)', message)
        if skipped:
            example_counts['skipped'] += int(skipped[1])
        if require_examples:
            problems.append(f'required example parsing unavailable: {message}')

    paths = [str(root / p) for p in docs if p != 'AGENTS.md']
    problems.extend(strip_root(problem, root)
                    for problem in tla_check(paths, root=root, runner=example_runner, note=example_note))
    if require_examples and not example_counts['available'] and not example_counts['skipped']:
        why = 'cannot parse a trivial module' if example_counts['probed'] else 'missing'
        problems.append(f'required example parsing unavailable: target/test-release/tlx {why}; '
                        'build with cargo build --profile test-release -p tlx')
    executed, failed, skipped = (example_counts[k] for k in ('executed', 'failed', 'skipped'))
    note(f'TLA+ parse-only: selected={executed + skipped} executed={executed} '
         f'passed={executed - failed} failed={failed} skipped={skipped}; model execution is not checked')
    from benchmarking.bench_records import check as performance_check
    problems.extend(performance_check(root, sources=False))
    return problems, docs, code


def check(root='.', require_examples=False):
    """Return the problems of the checkout at `root` without printing or changing cwd."""
    problems, _, _ = analyze(root, require_examples)
    return problems


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', nargs='?', default='.')
    parser.add_argument('--require-examples', action='store_true',
                        help='fail if complete TLA+ modules cannot be parsed; does not run models')
    args = parser.parse_args(argv)
    root = Path(args.root).resolve()
    problems, docs, code = analyze(root, args.require_examples, note=print)
    for problem in problems:
        print(problem)
    absent = [p for p in PUBLISHED_DOCS if not (root / p).is_file()]
    if absent:
        print(f'documents: absent from this checkout, not checked: {", ".join(absent)}')
    print(f'-- {len(problems)} problems; {len(docs)} current docs, {len(code)} code/skill files scanned')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main())
