#!/usr/bin/env python3
"""The benchmark report entrypoint: migrate the history, render it and check it.

`migrate`, `report` and `check` are this file's commands. `render` is the one
pure function that turns stored measurements into `docs/performance.md`, and
`check` is the standalone gate `doccheck` runs over those exact bytes.

The store is `benchmarking.records`, the artifact adapters and their import
transactions are `benchmarking.legacy`, the keyed TLC baseline cache is
`benchmarking.baselines`, selection and twin pairing are `benchmarking.cohorts`,
and the report/chart renderers are `benchmarking.performance_doc`. This module
is the entrypoint over them (HARNESS-03), and re-exports the library names that
callers outside it still import from here. The `migrate` *command* is
`migrate_command`: the library's `migrate` is one step of it and stays a
library entry, because a caller that drives the transaction on a root of its
own (a fixture) is not the command.
"""

if __package__ in (None, ""):
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import argparse
import hashlib
import json
from pathlib import Path

from benchmarking import chart as bench_chart, machine as bench_machine, models as bench_models

# The store, its adapters, the keyed baseline cache and the pure report
# renderers are the library modules under `benchmarking/`. `cached_tlc`,
# `content_digest` and `ingest` are also re-exported through this module: the
# disk/liveness/profile/ttfr lanes and `test_storage` still import them from
# the entrypoint. The library is authoritative for each of them.
from benchmarking.baselines import cached_tlc, content_digest, historical_match
from benchmarking.cohorts import (FLAGSHIP, REDUCED_MODES, TWIN_MODE, cold_twin, cold_twin_key, cold_twins,
                                  eligible, eligible_cold, flagship, is_unreduced_twin, latest_rows, paired_rows,
                                  scaling_identity, summary_key, twin_key, unreduced_twin, unreduced_twins)
from benchmarking.legacy import (LEGACY_MARKDOWN, ingest, json_sources, measurement_rows, migrate, missing_input,
                                 source_bytes, source_measurements)
from benchmarking.performance_doc import (CHART_PATH, SECTIONS, number, optimizations, reduction_note, ref, render,
                                          render_chart, rss_ratio, store_file)
from benchmarking.records import (COMPLETE, KEY_IDENTITY, METRICS, ROOT, VERSION, ArchiveError, apply_receipt,
                                  digest, dump, evidence, exit_ok, load_records, measurement_key, normalize, peak_rss,
                                  receipt_revisions, record_path, store_stem, validate)
from harness.git import run as run_git


def loose_key(r):
    """A row's key without the input digest: the dimensions that decide which
    measurement a row is, for a reader that has to recognise a row whose digest
    migration completed by adopting the current model bytes."""
    k = measurement_key(r)
    return json.dumps({d: k[d] for d in KEY_IDENTITY[r['tool']] if d != 'content_digest'},
                      sort_keys=True, default=str)


def store_text(root, name):
    """The text of the store file `name` under `root`, or the refusal naming it.

    The report is rendered *from* the store, so a checkout of the published
    sources - which has no store (docs/benchmarking.md section 6.2) - has
    nothing to render from: the refusal names the file this checkout lacks and
    exits non-zero instead of raising `FileNotFoundError` out of `read_text`.
    Rendering an empty report instead is not an option, and it is why `check`
    may report "0 problems" for the same absent file while this may not: a
    report that renders nothing reads exactly like one that found nothing.

    The words are `benchmarking.legacy.missing_input`'s, which is what every
    reader of the store reaches, so this reader and the suite commands name a
    missing file in the same sentence rather than in two that drift.
    """
    try:
        return (root / name).read_text()
    except FileNotFoundError:
        raise SystemExit(missing_input(root / name, root))


def require_store(root=ROOT):
    """Read the versioned suite manifest, or name the missing checkout input."""
    return json.loads(store_text(root, 'bench/suite.json'))


def migrate_command(root=ROOT):
    """The `migrate` command: the store's manifest first, then the transaction.

    Migration re-derives the store and the command renders the report from it
    straight after, so a checkout without the store has nothing to migrate and
    nothing to render. The refusal is the command's, not the transaction's:
    `benchmarking.legacy.migrate` writes `bench/migration.json` and realigns
    `bench/records`, so a check after it leaves a store behind a command that
    failed - a tree the user did not choose. A caller that drives the
    transaction on a root of its own (a fixture) imports it from
    `benchmarking.legacy` and keeps the library's behaviour, which is why this
    is a name of its own rather than the re-exported `migrate`.
    """
    require_store(root)
    return migrate(root)


def _refresh_baseline_inputs(existing, mids, current, version):
    """Merge freshly hashed suite inputs without clobbering absent-checkout digests."""
    updated = dict(existing or {})
    for mid in mids:
        m = current.get(mid)
        if not m or not m.get('tla') or not m.get('cfg'):
            continue
        digest_val = content_digest(m)
        if digest_val is None:
            continue
        prev = updated.get(mid) or {}
        updated[mid] = {
            'content_digest': digest_val,
            'tlc_version': version if version is not None else prev.get('tlc_version'),
        }
    return updated


def policy(root=ROOT, refresh=False):
    root = Path(root)
    path = root / 'bench/report-policy.json'
    records = load_records(root)
    h = json.loads(path.read_text()) if path.exists() else {'schema_version': VERSION, 'stale_after_revisions': 20, 'ages': {}}
    if refresh or not path.exists():
        p = run_git('rev-parse', 'HEAD', cwd=root)
        if p.returncode == 0:
            h['reference_revision'] = p.stdout.strip()
            h['ages'] = {}
            for rev in sorted({r['revision'] for r in records if r['revision']}):
                rev = rev.removesuffix('-dirty')
                p = run_git('merge-base', '--is-ancestor', rev, 'HEAD', cwd=root, text=False)
                if p.returncode == 0:
                    p = run_git('rev-list', '--count', rev + '..HEAD', cwd=root)
                    h['ages'][rev] = int(p.stdout) if p.returncode == 0 else None
                else:
                    h['ages'][rev] = None
        else:
            h.setdefault('reference_revision', None)
            h.setdefault('ages', {})
        if root.resolve() == ROOT.resolve():
            suite = require_store(root)
            mids = [m['id'] for m in suite['models']]
            current = bench_models.oracle(mids)
            version = bench_machine.tla2tools_info().get('revision')
            h['baseline_inputs'] = _refresh_baseline_inputs(h.get('baseline_inputs'), mids, current, version)
        dump(path, h)
    return h


def generate(root=ROOT, refresh=False):
    root = Path(root)
    records = load_records(root)
    if not records and require_store(root).get("models"):
        raise SystemExit("no benchmark measurements: restore a verified data snapshot before generating the report")
    h = policy(root, refresh)
    suite = require_store(root)
    text = render(records, suite, stale_after=h['stale_after_revisions'], ages=h['ages'],
                  baseline_inputs=h.get('baseline_inputs'), report_note=h.get('report_note'))
    p = root / 'docs/performance.md'
    p.parent.mkdir(parents=True, exist_ok=True)
    if not p.exists() or p.read_text() != text:
        p.write_text(text)
    chart = render_chart(records)
    cp = root / CHART_PATH
    if chart is not None:
        cp.parent.mkdir(parents=True, exist_ok=True)
        if not cp.exists() or cp.read_text() != chart:
            cp.write_text(chart)
    elif cp.exists():
        cp.unlink()
    return text


def check(root=ROOT, *, sources=True):
    """Standalone gate, called by doccheck (therefore merge_gate and done_check)."""
    root = Path(root)
    if not (root / 'bench/suite.json').exists():
        return []  # small doccheck test fixtures do not contain a benchmark suite
    if (not sources and not any((root / "bench" / directory).exists() for directory in ("records", "tlc-baselines"))
            and not json_sources(root) and not (root / "bench/migration.json").exists()):
        print("benchmark report evidence: measurement data absent; report reproduction not checked")
        return []
    problems = []
    try:
        h = json.loads((root / 'bench/report-policy.json').read_text())
        records = load_records(root)
        known = {r['id']: r for r in records}
        want = render(records, json.loads((root / 'bench/suite.json').read_text()),
                      stale_after=h['stale_after_revisions'], ages=h['ages'],
                      baseline_inputs=h.get('baseline_inputs'), report_note=h.get('report_note'))
        if not (root / 'docs/performance.md').exists() or (root / 'docs/performance.md').read_text() != want:
            problems.append('performance report differs from records; regenerate with python3 scripts/bench.py report')
        want_chart = render_chart(records)
        chart_path = root / CHART_PATH
        if want_chart is not None:
            if not chart_path.exists() or chart_path.read_text() != want_chart:
                problems.append('performance chart differs from records; regenerate with python3 scripts/bench.py report')
        elif chart_path.exists():
            problems.append('stale performance chart without matched baselines; regenerate with python3 scripts/bench.py report')
        if not sources:
            return problems
        # `load_records` above already refused a store file whose envelope, key,
        # filename and measurement disagree, so what is left to check is that
        # the store is exactly the store the sources derive.
        by_stem, by_source = {}, {}
        for r in records:
            by_stem[store_stem(r)] = r
            by_source.setdefault(r['provenance']['source'], []).append(r)
        kept_loose = {}
        for r in records:
            kept_loose.setdefault(loose_key(r), []).append(r)
        receipts = receipt_revisions(root)
        for source in json_sources(root):
            data = source_bytes(root, source)
            if data is None:
                continue
            raw = apply_receipt(json.loads(data), source, receipts)
            for row, ptr, kw in measurement_rows(raw):
                normalized = normalize(raw, row, source, ptr, **kw)
                old = known.get(normalized['id'])
                if (old is not None and 'count_problems' in normalized['provenance']
                        and old['provenance'].get('count_problems') != normalized['provenance']['count_problems']):
                    problems.append(f'{source}{ptr}: expectation diagnostics differ; run python3 scripts/bench.py migrate')
                    continue
                if old is not None and all(old[k] == normalized[k] for k in ('model', 'mode', 'workers', 'metrics', 'counts', 'configuration')):
                    continue
                # A row the store does not hold by id is fine when a stronger
                # measurement of the same key is stored instead: that is what
                # "one file per key" means, and the superseded row stays
                # readable in its own source. The key is compared without the
                # input digest, because migration completes a legacy row's key
                # by adopting the current model bytes when the verdict and the
                # counts match the oracle exactly.
                if any(evidence(x) >= evidence(normalized) for x in kept_loose.get(loose_key(normalized), [])):
                    continue
                problems.append(f'{source}{ptr}: unimported/changed measurement; run python3 scripts/bench.py migrate')
        # Reverse direction: every stored row must still be produced by its
        # source, so clearing a source never keeps stale live records.
        for source, stored in sorted(by_source.items()):
            try:
                produced = source_measurements(root, source)
            except ArchiveError as e:
                # HARNESS-18: a retired artifact is only resolved provenance when
                # its pinned revision and SHA-256 check out; a locator that does
                # not resolve is refused by name, never read as "source absent".
                problems.append(f'{source}: archived provenance does not resolve ({e})')
                continue
            if produced is None:
                problems.append(f'{source}: source file is missing but its stored measurements remain; re-ingest or run python3 scripts/bench.py migrate')
                continue
            produced_ids = {r['id'] for r in produced}
            for r in stored:
                if r['id'] not in produced_ids:
                    problems.append(f'{source}: stored measurement {r["id"]} is no longer produced by its source; re-ingest or run python3 scripts/bench.py migrate')
    except (OSError, ValueError, KeyError, TypeError) as e:
        problems.append(f'performance records/report invalid: {e}')
    inventory_path = root / 'bench/migration.json'
    inventory = json.loads(inventory_path.read_text()) if inventory_path.exists() else {}
    frozen = inventory.get('legacy_markdown_sha256', {})
    # The frozen documents are retired from the tree and read at the pinned
    # revision, so this loop now only ever sees Markdown that should not exist:
    # a new ad hoc report, or a restored copy whose bytes drifted from the
    # recorded hash.
    for p in (root / 'bench').rglob('*.md'):
        rel = p.relative_to(root / 'bench').as_posix()
        if rel == 'README.md':
            continue  # versioned input/backup documentation, not measurement evidence
        if rel.removeprefix('archive/') not in LEGACY_MARKDOWN:
            problems.append(f'bench/{rel}: new ad hoc performance markdown; record via the suite')
        elif rel.removeprefix('archive/') in frozen and hashlib.sha256(p.read_bytes()).hexdigest() != frozen[rel.removeprefix('archive/')]:
            problems.append(f'bench/{rel}: historical performance markdown is frozen; record via the suite')
    return problems


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('command', choices=['migrate', 'report', 'check'])
    p.add_argument('--root', type=Path, default=ROOT)
    a = p.parse_args()
    if a.command == 'migrate':
        # Migration is a re-derivation of the store, not a re-dating of the
        # report: it must leave the report policy and the generated report
        # untouched when nothing about the measurements changed, or every fold
        # produces a noise commit (BENCH-01).
        rs = migrate_command(a.root)
        generate(a.root)
        print(f'{len(rs)} canonical measurements migrated; archived sources read at the pinned revision')
    elif a.command == 'report':
        generate(a.root)
    else:
        errors = check(a.root)
        print('\n'.join(errors) if errors else 'performance report: 0 problems')
        return bool(errors)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
