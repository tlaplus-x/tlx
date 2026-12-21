"""Markdown and chart rendering over selected benchmark cohorts.

`render` turns stored measurements into `docs/performance.md` and `render_chart`
turns the same paired cohorts into the pure data `benchmarking.chart` consumes
for `docs/assets/performance.svg`. Both are deterministic and read only the
rows and policy passed in; selection and twin pairing live in
`benchmarking.cohorts` (DOC-04, DOC-05, HARNESS-03).
"""
import json
import statistics

from benchmarking import chart as bench_chart
from benchmarking import cohorts as cohort_rules
from benchmarking.baselines import historical_match
from benchmarking.records import COMPLETE, METRICS, peak_rss, record_path


SECTIONS = ('Summary', 'Default mode end-to-end vs TLC (whole corpus)', 'Compiled tier per model (deprecated)',
            'External industrial models', 'Liveness', 'Trace validation', 'Multi-core scaling',
            'Beyond memory (-maxmem / cgroup)', 'Interpreter (-interp vs TLC 1w)', 'Coverage and gaps')
CHART_PATH = 'docs/assets/performance.svg'


def store_file(r):
    """The store file a row lives in, as text, relative to the report.

    The current store ships with the sources. Each link resolves from the
    report's directory to the canonical record for this measurement key.
    """
    return f"[record](../{record_path(r)})"


def ref(r, label=None):
    """A record as the report names it: its provenance and its store file."""
    label = label or f"{r['revision'] or 'unknown revision'}; {r['instance']['type'] or 'unknown instance'}; {r['date'] or 'unknown date'}"
    return f"{label} ({store_file(r)})"


def number(value, suffix=''):
    return '—' if value is None else f'{value:.2f}{suffix}'


def rss_ratio(r, tc):
    """TLC / tlx peak-RSS ratio of a matched pair, or None when either is unknown.

    Both sides are read with the store's own `peak_rss`, so the report, the
    import and `history-report` name the same statistic: the median of the
    finite positive peak-RSS samples. TLC's footprint is often larger than
    tlx's, so a value above one means tlx used less memory.
    """
    if not tc:
        return None
    tlx_rss, tlc_rss = peak_rss(r['metrics']), peak_rss(tc['metrics'])
    return tlc_rss / tlx_rss if tlx_rss and tlc_rss else None


def optimizations(r):
    """The optimizations the row's own samples name, in record order.

    A run that reduced its search says so in its `Optimizations:` line
    (docs/usage.md section 6.3), and the samples carry that line; a reduced
    row's ratio compares a reduced search with TLC's unreduced one, so the
    report has to label it. The label is that statement and nothing else: a
    count difference is not a substitute, because the default-mode contract
    permits one for reasons the record does not state (docs/compat.md section
    0), and a row that names no optimization is never marked for it.
    """
    raw = r.get('raw_result') or {}
    named = []
    for sample in [*(raw.get('samples') or []), *(raw.get('warmups') or [])]:
        # (The disk lane stores `samples` as telemetry vectors, not dicts.)
        if not isinstance(sample, dict):
            continue
        for name in sample.get('optimizations') or []:
            if name not in named:
                named.append(name)
    return tuple(named)


def reduction_note(r):
    """One row's `tlx optimizations` cell: what the record states, or why not.

    `none` requires every recorded sample to state its optimization list and
    name nothing. A sample without the key leaves the cell `unknown`: the
    record does not say what that run used, and the older compatible samples
    have exactly that shape, so absence must not read as "no optimization".
    """
    named = optimizations(r)
    if named:
        return '; '.join(named)
    raw = r.get('raw_result') or {}
    samples = [*(raw.get('samples') or []), *(raw.get('warmups') or [])]
    return 'none' if samples and all(isinstance(s, dict) and 'optimizations' in s for s in samples) else 'unknown'


def _prepare_summary(records):
    """Select the latest eligible warm and cold rows and group matched pairs by cohort."""
    ordered = sorted(records, key=lambda r: (r['date'] or '', r['id']))
    by_id = {r['id']: r for r in ordered}
    # Latest per model/mode/workers/machine/category/config; never pool machines.
    rows = cohort_rules.latest_rows(ordered)
    paired = {r["id"]: tc for r, tc in cohort_rules.paired_rows(rows, by_id)}

    def baseline(r):
        return paired.get(r["id"])

    def ratio(r):
        tc = baseline(r)
        return tc['metrics']['wall_s'] / r['metrics']['wall_s'] if tc else None

    groups = cohort_rules.group_by_cohort(rows, ratio)

    cold_rows = [r for r in cohort_rules.latest_rows(ordered, predicate=cohort_rules.eligible_cold)
                 if r.get('mode') == 'default']
    cold_paired = {r["id"]: tc for r, tc in cohort_rules.paired_rows(cold_rows, by_id)}

    def cold_baseline(r):
        return cold_paired.get(r["id"])

    def cold_ratio(r):
        tc = cold_baseline(r)
        return tc['metrics']['wall_s'] / r['metrics']['wall_s'] if tc else None

    cold_groups = cohort_rules.group_by_cohort(cold_rows, cold_ratio)
    return ordered, rows, baseline, ratio, groups, cold_rows, cold_baseline, cold_ratio, cold_groups


def _chart_groups(groups, baseline, ratio):
    """Project summary cohorts into the pure data shape `benchmarking.chart` expects."""
    out = {}
    for key, models in groups.items():
        entries = []
        for r in models.values():
            w_ratio = ratio(r)
            if w_ratio is None:
                continue
            entries.append({
                'model': r['model'],
                'wall_ratio': w_ratio,
                'rss_ratio': rss_ratio(r, baseline(r)),
                'reduced': bool(optimizations(r)),
            })
        if entries:
            out[key] = entries
    return out


def render_chart(records):
    """Pure deterministic SVG rendering for `docs/assets/performance.svg`, or None."""
    _, _, baseline, ratio, groups, _, cold_baseline, cold_ratio, cold_groups = _prepare_summary(records)
    cold = _chart_groups(cold_groups, cold_baseline, cold_ratio) if cold_groups else None
    return bench_chart.render_svg(_chart_groups(groups, baseline, ratio), cold_groups=cold)


def _report_intro(has_twins, cold_rows, report_note):
    """The report preface and its conditionally included methodology notes."""
    out = ['# Performance', '',
           'Generated by `python3 scripts/bench.py report` from the current canonical measurement store in this repository. Do not edit numbers by hand.', '',
           'Times are median process wall/CPU seconds; RSS is MiB. Ratios use the same model, instance, architecture, worker count, '
           'verdict (also distinct count outside default mode for single-worker runs and successful searches). The memory ratios pair the TLC baseline\'s peak RSS with the tlx run\'s, '
           'so a value above one means tlx used less peak memory; a missing or zero measurement stays unknown (`—`) rather than being '
           'read as a zero-byte footprint. Historical matches without a content digest are provisional; they cannot satisfy the current baseline cache. '
           'Unknown metadata stays unknown. Diagnostic samples, loaded or experimental A/B variants are excluded from headlines. '
           'Each number is named by the record it came from: the Evidence column carries that record\'s revision, instance, date and '
           'store file. The current measurement store ships with the sources ([benchmarking.md](benchmarking.md) section 6); '
           'the record links can be inspected in a fresh clone.',
           'A tlx time is the median of the timed samples, and each timed sample is a separate process run that follows a discarded '
           'warm-up. The native library a timed run uses may already be in the cache the warm-up filled, and that cache is shared '
           'by the configurations of one batch instead of being isolated per configuration, so the discarded run is not a '
           'cold-cache measurement ([benchmarking.md](benchmarking.md) section 1 owns the protocol); a cold-cache number needs the '
           'fresh-cache conditions the `ttfr` lane states. A TLC time is its one process, including its own start-up.',
           'A row whose record names optimizations (`tlx optimizations` below: the run\'s own `Optimizations:` line, '
           '[usage.md](usage.md) section 6.3) ran with them, so the counts are those of that reduced search. The column states '
           'what the record says about the tlx run; it does not claim the TLC baseline was unreduced, and the default-mode '
           'contract does not make a count difference a substitute for the record\'s own line ([compat.md](compat.md) section 0). '
           '`none` means every recorded sample states its optimization list and names none; `unknown` means the record does not '
           'state it for every sample.',
           'See [benchmark inputs and evidence](../bench/README.md) for verification and reproduction. '
           'Superseded measurements and backup archives are kept outside the published tree.', '']
    if has_twins:
        out += ['When the store holds one, a default-mode row is paired with its unreduced same-instance twin: an eligible '
                'tlx `-tlc` record with the same model, revision, instance type and architecture, worker count, input digest, '
                'TLC version, configuration (arguments, environment and memory limit) and recorded cache conditions. `-tlc twin s` '
                'is that record\'s timed wall time (cited in Evidence), and `-tlc / default` divides it by this row\'s, so a value '
                'above one is the factor the reduced search saved on the same machine; the TLC ratio beside it remains a comparison '
                'with TLC\'s own run. A row without a twin, or whose machine type, input digest or cache conditions are unknown, '
                'shows `—`: a ratio across unknown hosts, inputs or cache regimes is not quotable and no number is inferred.', '']
    if cold_rows:
        out += ['Cold-cache rows (`` `default` (cold) `` in Summary and `Cold wall s` / `TLC / cold` in per-model tables) '
                'are measured via `bench.py suite --cold-cache` with zero warm-ups and a fresh empty `TLX_CACHE` per timed '
                'sample (`provenance.cache.mode == "cold-per-sample"`). Cold twins pair on matching model, mode, instance '
                'type and architecture, worker count, configuration, input digest, and TLC version; missing or mismatched '
                'keys stay `—`.', '']
    if report_note:
        if not isinstance(report_note, str):
            raise ValueError('report_note must be a string')
        out += [report_note, '']
    return out


def _summary_section(*, groups, cold_groups, baseline, ratio, cold_baseline, cold_ratio, has_chart):
    """The Summary cohort medians table, including cold-cache rows."""
    out = []
    if has_chart:
        out += ['![tlx vs. TLC benchmark summary](assets/performance.svg)', '']
    active_groups = {k: v for k, v in groups.items() if k[2] != '-compile'}
    summary_entries = [
        ((k[0], k[1], k[2], 0, k[3]), ' / '.join(map(str, k)), list(models.values()), baseline, ratio)
        for k, models in active_groups.items()
    ]
    for k, models in cold_groups.items():
        summary_entries.append((
            (k[0], k[1], k[2], 1, k[3]),
            f"{k[0]} / {k[1]} / `default` (cold) / {k[3]}",
            list(models.values()), cold_baseline, cold_ratio,
        ))
    out += ['| Category / instance / mode / workers | Models | Median TLC / tlx | Range | Median TLC / tlx RSS | RSS range | Models with recorded optimizations | Evidence |',
            '|---|---:|---:|---:|---:|---:|---:|---|']
    for _, label, rs, base_fn, ratio_fn in sorted(summary_entries, key=lambda item: item[0]):
        vals = [ratio_fn(r) for r in rs]
        rss_vals = [x for x in (rss_ratio(r, base_fn(r)) for r in rs) if x is not None]
        rss_median = f'{statistics.median(rss_vals):.2f}×' if rss_vals else '—'
        rss_range = f'{min(rss_vals):.2f}–{max(rss_vals):.2f}×' if rss_vals else '—'
        reduced = sum(1 for r in rs if optimizations(r))
        refs = ', '.join(ref(r, r['model']) + ' / ' + ref(base_fn(r), 'TLC') for r in rs)
        out.append(f"| {label} | {len(rs)} | {statistics.median(vals):.2f}× | "
                   f"{min(vals):.2f}–{max(vals):.2f}× | {rss_median} | {rss_range} | {reduced} | {refs} |")
    if not summary_entries:
        out += ['No eligible records with a matching TLC baseline.']
    return out


def _coverage_section(records, rows, suite, *, stale_after, ages, baseline_inputs):
    """The Coverage and gaps table: per-model measurement and baseline state."""
    out = [f"Stale threshold: {stale_after} revisions, relative to the pinned report reference in `bench/report-policy.json`. "
           'Unknown/unreachable revisions are not recent. Baselines expire only when a key changes, never because time passes.', '',
           '| Model | Measurement coverage | TLC baseline coverage | Evidence |', '|---|---|---|---|']
    mids = sorted({m['id'] for m in suite.get('models', [])} | {r['model'] for r in records})
    for mid in mids:
        rr = [r for r in rows if r['model'] == mid]
        tc = [r for r in records if r['model'] == mid and r.get('tool') == 'tlc']
        recent = [r for r in rr if ages is not None and ages.get(r['revision']) is not None and ages[r['revision']] <= stale_after]
        missing = sorted({'default', '-interp'} - {r['mode'] for r in rr})
        status = 'missing record' if not rr else 'recent record' if recent else 'stale or unknown revision age'
        status += '; missing modes: ' + ', '.join(missing) if missing else ''
        base_status = ('missing baseline' if not tc else 'historical/unverified baseline (missing key provenance)' if not any(r['content_digest'] and r['tlc_version'] for r in tc) else 'baseline key recorded; validate against current inputs')
        current = (baseline_inputs or {}).get(mid)
        if current:
            valid = [r for r in tc if r['content_digest'] == current.get('content_digest') and r['tlc_version'] == current.get('tlc_version') and r['counts']['result'] in COMPLETE and r['metrics']['wall_s'] and not r['provenance'].get('count_problems')]
            if not valid:
                base_status = 'missing/stale baseline key (current content/TLC version differs or unverified)'
            else:
                required = {run['workers'] for m in suite.get('models', []) if m['id'] == mid for run in m.get('runs', [])}
                instances = sorted({r['instance']['type'] for r in rr + tc if r['instance']['type']})
                gaps = []
                for instance in instances:
                    missing_workers = sorted(required - {r['workers'] for r in valid if r['instance']['type'] == instance})
                    if missing_workers:
                        gaps.append(instance + ': ' + ', '.join(map(str, missing_workers)))
                base_status = 'current input key recorded' + ('; missing worker keys by instance: ' + '; '.join(gaps) if gaps else '')
        rejected = [r for r in records if r['model'] == mid and r['provenance'].get('count_problems')]
        if rejected:
            status += '; excluded expectation mismatches: ' + str(len(rejected))
        refs = ', '.join(ref(r) for r in (rr[-1:] + tc[-1:] + rejected)) or '—'
        out.append(f'| {mid} | {status} | {base_status} | {refs} |')
    return out


def _scaling_section(rows):
    """The Multi-core scaling efficiency table."""
    out = ['Efficiency is T(1) / (workers × T(workers)); only the same revision, mode, model, instance and arguments are compared. '
           'Unmeasured worker counts between one and the maximum remain gaps.', '',
           '| Model | Workers | Wall s | Efficiency | tlx optimizations | Evidence |', '|---|---:|---:|---:|---|---|']
    grouped = {}
    for r in rows:
        if 'scaling' in r['category'] or r['workers'] == 1:
            grouped.setdefault(cohort_rules.scaling_identity(r), {})[r['workers']] = r
    found = False
    for key, ws in sorted(grouped.items(), key=lambda item: json.dumps(item[0])):
        if len(ws) < 2 or 1 not in ws:
            continue
        found = True
        for w, r in sorted(ws.items()):
            eff = ws[1]['metrics']['wall_s'] / (w * r['metrics']['wall_s'])
            out.append(f"| {r['model']} | {w} | {number(r['metrics']['wall_s'])} | {number(100 * eff, '%')} | "
                       f"{reduction_note(r)} | {ref(r)} / {ref(ws[1], '1w')} |")
        gaps = sorted(set(range(1, max(ws) + 1)) - set(ws))
        if gaps:
            out.append(f"| {key[0]} | unmeasured: {', '.join(map(str, gaps))} | — | — | — | — |")
    if not found:
        out += ['No eligible records with a comparable one-worker measurement.']
    return out


def _detail_row(r, *, baseline, ratio, twin_of, cold_of, cold_baseline,
                show_cold, has_twins, ages, stale_after):
    """One per-model row of a detail table."""
    tc = baseline(r)
    twin = twin_of.get(r['id']) if has_twins else None
    cold = cold_of.get(r['id']) if show_cold else None
    cold_tc = cold_baseline(cold) if cold else None
    if cold and cold_tc is None and tc is not None and historical_match(cold, tc):
        cold_tc = tc
    counts = r['counts']
    count_text = ' / '.join(str(counts.get(k) if counts.get(k) is not None else '—') for k in ('result', 'distinct', 'generated', 'depth'))
    baseline_text = (number(tc['metrics']['wall_s']) + ' / ' + number(tc['metrics']['cpu_s'])) if tc else '—'
    tlc_rss_text = number(peak_rss(tc['metrics'])) if tc else '—'
    evidence = ref(r) + (' / ' + ref(tc, 'TLC ' + (tc['tlc_version'] or 'unknown version')) if tc else '')
    if cold:
        cold_rev = (cold.get('revision') or '').removesuffix('-dirty')
        cold_age = ages.get(cold_rev) if ages is not None and cold_rev else None
        stale_tag = f" (stale: {cold_age} rev)" if cold_age is not None and cold_age > stale_after else ''
        evidence += f" / [cold](../{record_path(cold)}){stale_tag}"
    if twin:
        # Every published number is named by its record: the twin's
        # time and factor cite the `-tlc` row they came from.
        evidence += ' / ' + ref(twin, '-tlc twin')
    configuration = r['configuration']
    label = r['model'] + ' / ' + r['mode']
    args = configuration.get('args', [])
    if '-maxmem' in args and args.index('-maxmem') + 1 < len(args):
        label += ' / -maxmem ' + args[args.index('-maxmem') + 1]
    if configuration.get('cgroup_mib'):
        label += f" / cgroup {configuration['cgroup_mib']} MiB"
    line = (f"| {label} | {r['workers']} | {count_text} | "
            + ' | '.join(number(peak_rss(r['metrics'])) if k == 'rss_mib' else number(r['metrics'][k])
                         for k in METRICS)
            + f" | {baseline_text} | {tlc_rss_text} | {number(ratio(r), '×')} | ")
    if show_cold:
        cold_ratio_val = (cold_tc['metrics']['wall_s'] / cold['metrics']['wall_s']
                          if cold and cold_tc else None)
        line += f"{number(cold['metrics']['wall_s']) if cold else '—'} | {number(cold_ratio_val, '×')} | "
    line += f"{number(rss_ratio(r, tc), '×')} | "
    if has_twins:
        line += (f"{number(twin['metrics']['wall_s'])} | "
                 + f"{number(twin['metrics']['wall_s'] / r['metrics']['wall_s'], '×')} | " if twin
                 else '— | — | ')
    return line + f"{reduction_note(r)} | {evidence} |"


def _detail_section(section, *, rows, baseline, ratio, twin_of, cold_of,
                    cold_baseline, cold_rows, has_twins, ages, stale_after):
    """One per-model detail table section."""
    out = []
    predicates = {
        SECTIONS[1]: lambda r: r['mode'] == 'default' and 'corpus' in r['category'],
        SECTIONS[2]: lambda r: r['mode'] == '-compile',
        SECTIONS[3]: lambda r: 'external' in r['category'] or any(s in r['model'] for s in ('Raft', 'Zab', 'Mongo')),
        SECTIONS[4]: lambda r: 'liveness' in r['category'],
        SECTIONS[5]: lambda r: 'trace-validation' in r['category'],
        SECTIONS[7]: lambda r: 'beyond-memory' in r['category'],
        SECTIONS[8]: lambda r: r['mode'] == '-interp' and r['workers'] == 1,
    }
    rs = [r for r in rows if predicates[section](r)]
    if section == SECTIONS[1]:
        out += ['Corpus coverage is the manifest selection, including missing records. A partial selection is not a whole-corpus speedup. '
                'Each ratio here is the timed tlx run (after the discarded warm-up) against TLC\'s single process; the '
                '`tlx optimizations` column names the optimization the tlx record states, so a row whose tlx run was '
                'reduced says so.', '']
    elif section == SECTIONS[2]:
        out += ['**Deprecated:** Standalone `-compile` benchmark runs are no longer scheduled (`default` mode already runs the compiled tier) '
                'and are omitted from `## Summary`; historical records below are retained for provenance only.', '']
    if not rs:
        out += ['No eligible records. See Coverage and gaps.', '']
        return out
    show_cold = section in (SECTIONS[1], SECTIONS[3]) and (bool(cold_rows) or any(cold_of.get(r['id']) for r in rs))
    header = ('| Model / mode | Workers | Result / distinct / generated / depth | Wall s | CPU s | RSS MiB | '
              'Instructions | TLC wall / CPU s | TLC RSS MiB | TLC / tlx | TLC / tlx RSS | tlx optimizations | Evidence |')
    extra_numeric = (2 if show_cold else 0) + (2 if has_twins else 0)
    rule = '|---|---:|---|' + '---:|' * (8 + extra_numeric) + '---|---|'
    if show_cold:
        header = header.replace('| TLC / tlx |', '| TLC / tlx | Cold wall s | TLC / cold |')
    if has_twins:
        header = header.replace('| tlx optimizations | Evidence |',
                                '| -tlc twin s | -tlc / default | tlx optimizations | Evidence |')
    out += [header, rule]
    for r in rs:
        out.append(_detail_row(r, baseline=baseline, ratio=ratio, twin_of=twin_of, cold_of=cold_of,
                               cold_baseline=cold_baseline, show_cold=show_cold, has_twins=has_twins,
                               ages=ages, stale_after=stale_after))
    return out


def render(records, suite, *, stale_after=20, ages=None, baseline_inputs=None, report_note=None):
    """Pure deterministic rendering. Git ages are recorded in report-policy.json."""
    records, rows, baseline, ratio, groups, cold_rows, cold_baseline, cold_ratio, cold_groups = _prepare_summary(records)
    # (The whole store, not the report's latest-per-key rows: `latest` does not
    # key by revision, so a twin of an older revision would be evicted from it
    # by a newer run of the same mode and the valid pair silently lost.)
    twins = cohort_rules.unreduced_twins(records)
    twin_of = {r['id']: cohort_rules.unreduced_twin(r, twins) for r in rows}
    has_twins = any(twin_of.values())
    cold_by_key = cohort_rules.cold_twins(records)
    cold_of = {r['id']: cohort_rules.cold_twin(r, cold_by_key) for r in rows}
    cold_chart = _chart_groups(cold_groups, cold_baseline, cold_ratio) if cold_groups else None
    has_chart = bench_chart.render_svg(_chart_groups(groups, baseline, ratio), cold_groups=cold_chart) is not None
    out = _report_intro(has_twins, cold_rows, report_note)
    for section in SECTIONS:
        out += ['## ' + section, '']
        if section == 'Summary':
            out += _summary_section(groups=groups, cold_groups=cold_groups, baseline=baseline, ratio=ratio,
                                    cold_baseline=cold_baseline, cold_ratio=cold_ratio, has_chart=has_chart)
        elif section == 'Coverage and gaps':
            out += _coverage_section(records, rows, suite, stale_after=stale_after, ages=ages,
                                     baseline_inputs=baseline_inputs)
        elif section == 'Multi-core scaling':
            out += _scaling_section(rows)
        else:
            out += _detail_section(section, rows=rows, baseline=baseline, ratio=ratio,
                                   twin_of=twin_of, cold_of=cold_of, cold_baseline=cold_baseline,
                                   cold_rows=cold_rows, has_twins=has_twins, ages=ages, stale_after=stale_after)
        out += ['']
    return '\n'.join(out)
