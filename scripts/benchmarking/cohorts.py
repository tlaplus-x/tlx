"""Eligible-row selection, twin pairing, and cohort grouping for the report.

The report, the speedup inventory and the release comparison all read the
store through these selection rules so an auditor cannot quote a row the
published report would exclude (HARNESS-01, DOC-05). This module owns only
selection and pairing over stored rows; rendering lives in
`benchmarking.performance_doc` and store persistence in `benchmarking.records`.
"""
import json

from benchmarking.baselines import historical_match
from benchmarking.records import COMPLETE, exit_ok


def _lane_common(r):
    """Whether `r` is a non-diagnostic, unloaded tlx measurement that ran the model."""
    if 'diagnostic' in r.get('category', []):
        return False
    raw = r.get('raw_result') or {}
    if raw.get('result') == 'skipped' and raw.get('skipped') == 'deadline':
        return False
    c = r.get('configuration', {})
    return (r.get('tool') != 'tlc' and bool(r.get('revision'))
            and not c.get('hogs') and not any((c.get('env') or {}).values()))


def _warm_lane(r):
    c = r.get('configuration', {})
    return _lane_common(r) and c.get('variant') in (None, '', 'new', 'after', 'fix')


def _cold_lane(r):
    c = r.get('configuration', {})
    cache = (r.get('provenance') or {}).get('cache') or {}
    return _lane_common(r) and c.get('variant') == 'cold' and cache.get('mode') == 'cold-per-sample'


def _eligible_common(r):
    if not _lane_common(r):
        return False
    if r['provenance'].get('count_problems'):
        return False
    repetitions = r['provenance'].get('repetitions')
    if repetitions and repetitions['completed'] < repetitions['requested']:
        return False
    sample_results = r['provenance'].get('sample_results')
    if sample_results and any(not exit_ok(e.get('result'), e.get('exit')) for e in sample_results):
        return False
    return bool(r['counts']['result'] in COMPLETE and r['metrics']['wall_s'])


def eligible(r):
    return bool(_eligible_common(r) and _warm_lane(r))


def eligible_cold(r):
    """Whether `r` is an eligible cold-cache median measurement (`--cold-cache`)."""
    return bool(_eligible_common(r) and _cold_lane(r) and r.get('aggregation') == 'median')


# The run modes whose search is reduced by default, and the TLC-compatible mode
# that measures the same configuration unreduced. A companion `-tlc` run (or an
# equivalent `-compile` run passing `-tlc` with `compatibility is True`) is only
# a like-for-like twin when it was measured on the same instance (the store
# records the instance type and architecture), from the same revision and input,
# with the same worker count, TLC version and configuration.
REDUCED_MODES = ('default',)
TWIN_MODE = '-tlc'


def is_unreduced_twin(r):
    """Whether `r` is an eligible unreduced tlx `-tlc` measurement.

    Accepts both dedicated `mode == '-tlc'` runs and `-compile` runs passing
    `-tlc` with `configuration.compatibility is True`, because `tlx check
    -compile -tlc` executes the identical unreduced compiled search.
    """
    if r.get('tool') != 'tlx' or not eligible(r) or not r['metrics'].get('wall_s'):
        return False
    mode = r.get('mode')
    if mode == TWIN_MODE:
        return True
    c = r.get('configuration') or {}
    return mode == '-compile' and c.get('compatibility') is True and '-tlc' in (c.get('args') or [])


def twin_key(r):
    """The dimensions a reduced row and its unreduced twin must share, or None.

    Instance type and architecture stand for "the same instance": they are what
    the store records about the machine, and a ratio across machines is not
    quotable (docs/research/speedup-audit.md section 3, item 3). The input
    digest and the recorded cache conditions decide whether the two searched the
    same bytes under the same cache regime (F2/F3); they are part of the key
    because a warm and an isolated run differ by several times on fast models.

    `-tlc` is stripped from `configuration.args` so a `-compile` run with
    `args: ["-tlc", ...]` pairs with a `default` run carrying the same remaining
    arguments.

    Fails closed: a row whose machine type, architecture, input digest or cache
    provenance is unknown cannot be shown to be the same measurement, so it has
    no twin key and is never paired.
    """
    i = r.get('instance') or {}
    cache = (r.get('provenance') or {}).get('cache')
    if not i.get('type') or not i.get('arch') or not r.get('content_digest') or not cache:
        return None
    c = r.get('configuration') or {}
    args = tuple(a for a in (c.get('args') or []) if a != '-tlc')
    return (r['model'], r['revision'], i['type'], i['arch'], r['workers'],
            r['content_digest'], r['tlc_version'], args,
            json.dumps(c.get('env') or {}, sort_keys=True), c.get('cgroup_mib'), c.get('hogs') or 0,
            c.get('variant'), json.dumps(cache, sort_keys=True))


def unreduced_twins(rows):
    """Map each configuration's `twin_key` to the eligible unreduced `-tlc` row.

    Accepts both `mode == '-tlc'` and eligible `-compile` (`-tlc`,
    `compatibility is True`) records. Only an eligible row with a wall time is
    evidence, the same gate the report and the speedup inventory apply to a
    published row: a twin the report would reject cannot label a published
    ratio. The newest such row wins, with a dedicated `mode == '-tlc'` row
    winning an exact date tie.
    """
    out = {}
    for r in rows:
        if not is_unreduced_twin(r):
            continue
        key = twin_key(r)
        if key is None:
            continue
        rank = (r['date'] or '', r.get('mode') == TWIN_MODE, r['id'])
        prev = out.get(key)
        if prev is None or rank >= (prev['date'] or '', prev.get('mode') == TWIN_MODE, prev['id']):
            out[key] = r
    return out


def unreduced_twin(r, twins):
    """The same-instance unreduced twin of a default-mode row, or None.

    The store must hold an eligible tlx `-tlc` (or `-compile -tlc`) record whose
    configuration, revision, instance, worker count and input match this row's;
    otherwise there is no like-for-like number and the report prints none.
    """
    if r.get('tool') != 'tlx' or r.get('mode') not in REDUCED_MODES:
        return None
    if '-tlc' in ((r.get('configuration') or {}).get('args') or []):
        return None
    key = twin_key(r)
    if key is None:
        return None
    twin = twins.get(key)
    return twin if twin is not None and twin['id'] != r['id'] else None


def scaling_identity(r):
    args = r['configuration'].get('args', [])
    stripped, i = [], 0
    while i < len(args):
        if args[i] == '-workers':
            i += 2
        else:
            stripped.append(args[i])
            i += 1
    return (r['model'], r['revision'], r['instance']['type'], r['instance']['arch'], r['mode'],
            r['provenance']['source'], tuple(stripped), r['configuration'].get('cgroup_mib'))


#: The models a release is read by first: the external industrial
#: specifications and the corpus models whose id names Raft, Zab or Mongo
#: (docs/performance.md's flagship cohort).
FLAGSHIP = ('Raft', 'Zab', 'Mongo')


def flagship(model):
    """Whether a model belongs to the published report's flagship cohort."""
    return str(model).startswith('ext/') or any(name in str(model) for name in FLAGSHIP)


def summary_key(r):
    """The identity of one published measurement: model, mode, workers, machine,
    category and run configuration. Two rows with this key are the same
    measurement and only the newest is published, so machines and categories
    are never pooled."""
    return (r['model'], r['mode'], r['workers'], (r.get('instance') or {}).get('type'),
            (r.get('instance') or {}).get('arch'), tuple(r.get('category') or ()),
            tuple(r.get('configuration', {}).get('args', [])),
            r.get('configuration', {}).get('cgroup_mib'))


def cold_twin_key(r):
    """The dimensions a warm default row and its cold-cache twin must share, or None.

    Matches across revisions (like stored TLC baselines) so routine warm
    re-runs on unaffected models retain their cold-cache twin, while failing
    closed whenever instance type, architecture, input digest, or TLC version
    is unknown.
    """
    i = r.get('instance') or {}
    if not i.get('type') or not i.get('arch') or not r.get('content_digest') or not r.get('tlc_version'):
        return None
    c = r.get('configuration') or {}
    return (r['model'], r['mode'], i['type'], i['arch'], r['workers'],
            tuple(c.get('args') or ()), json.dumps(c.get('env') or {}, sort_keys=True),
            c.get('cgroup_mib'), r['content_digest'], r['tlc_version'])


def cold_twins(rows):
    """Map each `cold_twin_key` to the newest eligible cold-cache `default` row."""
    selected = latest_rows(
        rows, key=cold_twin_key,
        predicate=lambda r: eligible_cold(r) and r.get('mode') == 'default' and cold_twin_key(r) is not None,
        lane=lambda r: _cold_lane(r) and r.get('mode') == 'default' and cold_twin_key(r) is not None,
    )
    return {cold_twin_key(r): r for r in selected}


def cold_twin(r, by_key):
    """The matching cold-cache `default` twin of a warm row, or None."""
    if r.get('tool') != 'tlx' or r.get('mode') != 'default':
        return None
    key = cold_twin_key(r)
    if key is None:
        return None
    twin = by_key.get(key)
    return twin if twin is not None and twin['id'] != r['id'] else None


def latest_rows(records, *, key=None, order=None, predicate=None, lane=None):
    """The newest eligible row per measurement identity `key`.

    The report's selection rule ("latest by (date, id) in the measurement lane,
    retained only when eligible"), shared so an auditor cannot read a different
    set of rows than the published report: `speedup_audit` and the cross-release
    report call this instead of keeping their own copy. A newer non-diagnostic
    attempt in the same lane that times out or fails supersedes an older passing
    row rather than falling back to historical evidence (while shard-deadline
    skips and diagnostic runs do not). `key` defaults to `summary_key`; `order`
    sorts the result (another consumer's identity order); `predicate` defaults
    to `eligible`.
    """
    key = key or summary_key
    predicate = predicate or eligible
    if lane is None:
        if predicate is eligible:
            lane = _warm_lane
        elif predicate is eligible_cold:
            lane = _cold_lane
    latest = {}
    for r in sorted(records, key=lambda r: (r.get('date') or '', r['id'])):
        if lane is not None:
            if lane(r):
                latest[key(r)] = r
        elif predicate(r):
            latest[key(r)] = r
    rows = [r for r in latest.values() if predicate(r)] if lane is not None else list(latest.values())
    if order is not None:
        return sorted(rows, key=order)
    return sorted(rows, key=lambda r: (r['model'], r['mode'], r['workers'],
                                       (r.get('instance') or {}).get('type') or '', r['id']))


def paired_rows(rows, by_id):
    """`(row, baseline)` for every selected row the report pairs with TLC.

    A stored row names its TLC baseline by id; the pairing only holds when
    `baselines.historical_match` agrees on every dimension of the measurement.
    """
    out = []
    for r in rows:
        tc = by_id.get(r.get('baseline'))
        if tc is not None and historical_match(r, tc):
            out.append((r, tc))
    return out


def group_by_cohort(rows, ratio_fn):
    groups = {}
    for r in rows:
        if ratio_fn(r) is not None:
            for c in r['category']:
                if 'beyond-memory' in r['category'] and c != 'beyond-memory':
                    continue
                group = groups.setdefault((c, r['instance']['type'], r['mode'], r['workers']), {})
                if r['model'] not in group or (r['date'] or '') > (group[r['model']]['date'] or ''):
                    group[r['model']] = r
    return groups
