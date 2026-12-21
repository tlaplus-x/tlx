"""Pure deterministic SVG summary chart in scholarly paper style.

This module turns pre-aggregated summary cohorts from `benchmarking.bench_records`
into `docs/assets/performance.svg`. It performs no file I/O, imports only the
Python standard library (HARNESS-03), and produces byte-for-byte reproducible
XML styled like an academic systems/formal-methods paper figure (serif
typography, open left/bottom axes with outward major and minor ticks, muted
print-safe palette with SVG diagonal hatching for grayscale readability, and
`(a)`/`(b)` subfigure captions) so `scripts/bench.py report --check` and
`scripts/doccheck.py` can verify the published chart alongside
`docs/performance.md` (DOC-04, DOC-05).
"""

import html
import math
import statistics


# Canonical SA5.4XLARGE32 test suites shown in Panel (a) as paired 1w / 16w
# default-mode rows over the exact same matched model set (identical `n`).
PAIRED_COHORTS = (
    ('corpus', 'default', 'TLA+ Examples'),
    ('external', 'default', 'Industrial Specs'),
)

# Log-spaced speedup buckets for Panel (b)'s single-worker distribution histogram.
SPEEDUP_BUCKETS = (
    (0.0, 1.0, '<1×'),
    (1.0, 2.0, '1–2×'),
    (2.0, 5.0, '2–5×'),
    (5.0, 10.0, '5–10×'),
    (10.0, 25.0, '10–25×'),
    (25.0, 100.0, '25–100×'),
    (100.0, float('inf'), '≥100×'),
)

LOG_TICKS = (0.25, 0.5, 1.0, 2.0, 5.0, 10.0, 25.0, 50.0, 100.0, 250.0, 500.0, 1000.0)

FONT_SERIF = "'Linux Libertine', 'Liberation Serif', 'STIX Two Text', 'Times New Roman', Georgia, serif"
FONT_MONO = "'Liberation Mono', 'DejaVu Sans Mono', ui-monospace, Menlo, Consolas, monospace"

# Muted print-safe academic palette (distinct in both color and grayscale print).
COLOR_BG = '#ffffff'
COLOR_SHEET_BORDER = '#cccccc'
COLOR_INK = '#111111'
COLOR_SECONDARY = '#333333'
COLOR_MUTED = '#555555'
COLOR_GRID = '#d6d6d6'
COLOR_PARITY = '#444444'
COLOR_WALL = '#2b5c8f'
COLOR_WALL_TEXT = '#1d4066'
COLOR_RSS = '#6da38e'
COLOR_RSS_TEXT = '#2d5c49'
COLOR_OPT = '#d48c3b'


def _esc(text):
    return html.escape(str(text), quote=True)


def _quartiles(values):
    """Return `(q1, median, q3)` using inclusive quartiles, always ordered."""
    ordered = sorted(values)
    if len(ordered) == 1:
        v = ordered[0]
        return v, v, v
    q1, med, q3 = statistics.quantiles(ordered, n=4, method='inclusive')
    return q1, med, q3


def _fmt_ratio(value):
    if value is None:
        return '—'
    if value >= 100.0:
        return f'{value:.1f}×'
    return f'{value:.2f}×'


def _fmt_tick(value):
    if value < 1.0:
        return f'{value:g}×'
    return f'{int(value)}×'


def _nice_count_scale(peak):
    """Choose a clean Y-axis upper bound and tick step with headroom for bar labels."""
    target = peak * 1.08
    if target <= 5:
        return 5, 1
    if target <= 10:
        return 10, 2
    if target <= 25:
        return 25, 5
    if target <= 50:
        return 50, 10
    if target <= 100:
        step = 20
        top = int(math.ceil(target / step) * step)
        return max(top, 40), step
    step = 25 if target <= 150 else 50
    top = int(math.ceil(target / step) * step)
    return top, step


def _minor_log_ticks(axis_lo, axis_hi, major_ticks):
    """Return intermediate decade sub-ticks between `axis_lo` and `axis_hi`."""
    majors = {round(t, 9) for t in major_ticks}
    exp_lo = int(math.floor(math.log10(axis_lo)))
    exp_hi = int(math.ceil(math.log10(axis_hi)))
    out = []
    for exp in range(exp_lo, exp_hi + 1):
        base = 10.0 ** exp
        for mult in range(2, 10):
            val = mult * base
            if axis_lo + 1e-12 < val < axis_hi - 1e-12 and round(val, 9) not in majors:
                out.append(val)
    return out


def _select_instance(groups):
    """Pick the canonical instance deterministically (SA5.4XLARGE32 preferred)."""
    counts = {}
    for (_category, instance, _mode, _workers), entries in groups.items():
        if not instance or not entries:
            continue
        counts[instance] = counts.get(instance, 0) + len(entries)
    if not counts:
        return None
    if 'SA5.4XLARGE32' in counts:
        return 'SA5.4XLARGE32'
    return min(counts, key=lambda inst: (-counts[inst], inst))


def _select_cohorts_with_keys(groups, instance):
    """Select paired 1w/16w default-mode cohorts with their `(category, instance, mode, workers)` key."""
    selected = []
    for category, mode, prefix in PAIRED_COHORTS:
        entries_1w = groups.get((category, instance, mode, 1)) or []
        entries_16w = groups.get((category, instance, mode, 16)) or []
        if entries_1w and entries_16w:
            common = {e['model'] for e in entries_1w} & {e['model'] for e in entries_16w}
            if common:
                selected.append((f'{prefix} 1w', (category, instance, mode, 1),
                                 [e for e in entries_1w if e['model'] in common]))
                selected.append((f'{prefix} 16w', (category, instance, mode, 16),
                                 [e for e in entries_16w if e['model'] in common]))
                continue
        if entries_1w:
            selected.append((f'{prefix} 1w', (category, instance, mode, 1), entries_1w))
        if entries_16w:
            selected.append((f'{prefix} 16w', (category, instance, mode, 16), entries_16w))
    if selected:
        return selected
    candidates = [
        ((category, mode, workers), entries)
        for (category, inst, mode, workers), entries in groups.items()
        if inst == instance and entries and mode != '-compile'
    ]
    if not candidates:
        candidates = [
            ((category, mode, workers), entries)
            for (category, inst, mode, workers), entries in groups.items()
            if inst == instance and entries
        ]
    candidates.sort(key=lambda item: (-len(item[1]), item[0]))
    return [(f'{category} {mode} {workers}w', (category, instance, mode, workers), entries)
            for (category, mode, workers), entries in candidates[:5]]


def _select_cohorts(groups, instance):
    """Select paired 1w/16w default-mode cohorts for `instance`.

    When both 1w and 16w exist for a suite, restrict both rows to the exact
    intersection of matched models so 1w and 16w always compare identical sets.
    Falls back to the largest non-deprecated groups on synthetic fixtures.
    """
    return [(label, entries) for label, _key, entries in _select_cohorts_with_keys(groups, instance)]


def _select_distribution(cohorts):
    """Select the primary suite for Panel (b)'s speedup distribution."""
    primary_label = f'{PAIRED_COHORTS[0][2]} 1w'
    for label, entries in cohorts:
        if label == primary_label and entries:
            return label, entries
    if not cohorts:
        return None, []
    return max(cohorts, key=lambda item: (len(item[1]), item[0]))


def _log_bounds(cohort_stats):
    """Choose clean log10 axis bounds covering 1x and every plotted median/IQR."""
    vals = [1.0]
    for stat in cohort_stats:
        for triple in (stat['wall'], stat['rss']):
            if triple is not None:
                vals.extend(v for v in triple if v > 0)
        if stat.get('cold_wall') and stat['cold_wall'] > 0:
            vals.append(stat['cold_wall'])
    lo_val = min(vals)
    hi_val = max(vals)
    axis_lo = LOG_TICKS[0]
    for tick in LOG_TICKS:
        if tick <= lo_val + 1e-12:
            axis_lo = tick
    axis_hi = LOG_TICKS[-1]
    for tick in LOG_TICKS:
        if tick >= max(hi_val, 2.0) - 1e-12:
            axis_hi = tick
            break
    if axis_hi <= axis_lo:
        axis_hi = axis_lo * 10.0
    ticks = [t for t in LOG_TICKS if axis_lo - 1e-12 <= t <= axis_hi + 1e-12]
    return axis_lo, axis_hi, ticks


def _chart_layout(groups, cold_groups):
    """Resolve cohorts, geometry and scales from the summary groups."""
    instance = _select_instance(groups)
    if instance is None:
        return None
    keyed_cohorts = _select_cohorts_with_keys(groups, instance)
    cohorts = [(label, entries) for label, _key, entries in keyed_cohorts]
    dist_title, dist_entries = _select_distribution(cohorts)
    if not cohorts or not dist_entries:
        return None

    cold_groups = cold_groups or {}
    cohort_stats = []
    for label, group_key, entries in keyed_cohorts:
        wall_vals = [e['wall_ratio'] for e in entries if e['wall_ratio'] and e['wall_ratio'] > 0]
        if not wall_vals:
            continue
        rss_vals = [e['rss_ratio'] for e in entries if e.get('rss_ratio') and e['rss_ratio'] > 0]
        reduced = sum(1 for e in entries if e.get('reduced'))
        cold_entries = cold_groups.get(group_key) or []
        cold_vals = [e['wall_ratio'] for e in cold_entries if e['wall_ratio'] and e['wall_ratio'] > 0]
        cohort_stats.append({
            'label': label,
            'count': len(wall_vals),
            'reduced': reduced,
            'wall': _quartiles(wall_vals),
            'rss': _quartiles(rss_vals) if rss_vals else None,
            'cold_wall': statistics.median(cold_vals) if cold_vals else None,
        })
    if not cohort_stats:
        return None

    has_cold = any(stat['cold_wall'] is not None for stat in cohort_stats)
    axis_lo, axis_hi, x_ticks = _log_bounds(cohort_stats)
    minor_ticks = _minor_log_ticks(axis_lo, axis_hi, x_ticks)
    log_lo = math.log10(axis_lo)
    log_hi = math.log10(axis_hi)

    by_label = {stat['label']: stat for stat in cohort_stats}
    has_reduction_skew = any(
        f'{prefix} 1w' in by_label
        and f'{prefix} 16w' in by_label
        and by_label[f'{prefix} 1w']['reduced'] != by_label[f'{prefix} 16w']['reduced']
        for _, _, prefix in PAIRED_COHORTS
    )
    width = 960
    height = 488 if has_reduction_skew else 472

    # Subfigure (a) geometry: open left/bottom spines + right numeric column.
    plot_l_x0, plot_l_x1 = 170.0, (382.0 if has_cold else 420.0)
    plot_l_y0, plot_l_y1 = 126.0, 368.0
    val_col_x = 488.0 if has_cold else 474.0

    # Subfigure (b) geometry: open left/bottom spines, stacked histogram.
    plot_r_x0, plot_r_x1 = 550.0, 932.0
    plot_r_y0, plot_r_y1 = 142.0, 368.0

    dist_walls = [e['wall_ratio'] for e in dist_entries if e['wall_ratio'] and e['wall_ratio'] > 0]
    dist_rss = [e['rss_ratio'] for e in dist_entries if e.get('rss_ratio') and e['rss_ratio'] > 0]
    dist_med_wall = statistics.median(dist_walls)
    dist_med_rss = statistics.median(dist_rss) if dist_rss else None
    faster_count = sum(1 for v in dist_walls if v > 1.0)
    reduced_total = sum(1 for e in dist_entries if e.get('reduced'))
    unreduced_total = len(dist_entries) - reduced_total

    buckets = []
    for lo, hi, label in SPEEDUP_BUCKETS:
        in_bucket = [e for e in dist_entries if lo <= e['wall_ratio'] < hi]
        red = sum(1 for e in in_bucket if e.get('reduced'))
        buckets.append((label, len(in_bucket) - red, red, len(in_bucket)))
    max_bucket = max((total for _, _, _, total in buckets), default=1)
    y_max, y_step = _nice_count_scale(max_bucket)
    row_step = (plot_l_y1 - plot_l_y0) / len(cohort_stats)
    slot_w = (plot_r_x1 - plot_r_x0) / len(buckets)

    layout = {
        'instance': instance,
        'dist_title': dist_title,
        'dist_entries': dist_entries,
        'cohort_stats': cohort_stats,
        'has_cold': has_cold,
        'axis_lo': axis_lo,
        'axis_hi': axis_hi,
        'x_ticks': x_ticks,
        'minor_ticks': minor_ticks,
        'log_lo': log_lo,
        'log_hi': log_hi,
        'has_reduction_skew': has_reduction_skew,
        'width': width,
        'height': height,
        'plot_l_x0': plot_l_x0,
        'plot_l_x1': plot_l_x1,
        'plot_l_y0': plot_l_y0,
        'plot_l_y1': plot_l_y1,
        'val_col_x': val_col_x,
        'plot_r_x0': plot_r_x0,
        'plot_r_x1': plot_r_x1,
        'plot_r_y0': plot_r_y0,
        'plot_r_y1': plot_r_y1,
        'dist_walls': dist_walls,
        'dist_med_wall': dist_med_wall,
        'dist_med_rss': dist_med_rss,
        'faster_count': faster_count,
        'reduced_total': reduced_total,
        'unreduced_total': unreduced_total,
        'buckets': buckets,
        'y_max': y_max,
        'y_step': y_step,
        'row_step': row_step,
        'bar_h': min(12.5, max(8.5, row_step * 0.26)),
        'bar_gap': 4.0,
        'slot_w': slot_w,
        'hist_bar_w': min(34.0, slot_w * 0.62),
        'div_x': plot_r_x0 + slot_w,
        'x_parity': None,
    }
    layout['x_parity'] = _x_log(1.0, layout)
    return layout


def _x_log(val, layout):
    clamped = min(max(val, layout['axis_lo']), layout['axis_hi'])
    frac = (math.log10(clamped) - layout['log_lo']) / (layout['log_hi'] - layout['log_lo'])
    return layout['plot_l_x0'] + frac * (layout['plot_l_x1'] - layout['plot_l_x0'])


def _y_count(count, layout):
    return layout['plot_r_y1'] - (count / layout['y_max']) * (layout['plot_r_y1'] - layout['plot_r_y0'])


def _render_defs_and_header(layout):
    """The SVG root, shared defs/styles, figure header and subfigure legends."""
    width, height = layout['width'], layout['height']
    instance = layout['instance']
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}" role="img" '
        f'aria-label="tlx vs. TLC benchmark summary on {_esc(instance)}">',
        f'  <title>tlx vs. TLC Benchmark Performance ({_esc(instance)})</title>',
        '  <defs>',
        '    <pattern id="pat-rss" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(45)">',
        f'      <rect width="6" height="6" fill="{COLOR_RSS}"/>',
        '      <line x1="0" y1="0" x2="0" y2="6" stroke="#ffffff" stroke-width="1.3" stroke-opacity="0.45"/>',
        '    </pattern>',
        '    <pattern id="pat-opt" width="5.5" height="5.5" patternUnits="userSpaceOnUse" patternTransform="rotate(-45)">',
        f'      <rect width="5.5" height="5.5" fill="{COLOR_OPT}"/>',
        '      <line x1="0" y1="0" x2="0" y2="5.5" stroke="#111111" stroke-width="1.0" stroke-opacity="0.32"/>',
        '    </pattern>',
        '  </defs>',
        '  <style>',
        f'    text {{ font-family: {FONT_SERIF}; }}',
        f'    .mono {{ font-family: {FONT_MONO}; font-size: 9.5px; }}',
        f'    .title {{ font-size: 15.5px; font-weight: 700; fill: {COLOR_INK}; }}',
        f'    .subtitle {{ font-size: 11px; font-style: italic; fill: {COLOR_MUTED}; }}',
        f'    .subfig {{ font-size: 12.5px; font-weight: 700; fill: {COLOR_INK}; }}',
        f'    .legend {{ font-size: 10.5px; fill: {COLOR_SECONDARY}; }}',
        f'    .cohort-name {{ font-size: 11px; font-weight: 700; fill: {COLOR_INK}; }}',
        f'    .cohort-meta {{ font-size: 9.8px; fill: {COLOR_MUTED}; }}',
        f'    .tick {{ font-size: 10px; fill: {COLOR_SECONDARY}; }}',
        f'    .axis-title {{ font-size: 10.5px; fill: {COLOR_SECONDARY}; }}',
        f'    .val-wall {{ font-size: 10.5px; font-weight: 700; fill: {COLOR_WALL_TEXT}; }}',
        f'    .val-rss {{ font-size: 10.5px; font-weight: 700; fill: {COLOR_RSS_TEXT}; }}',
        f'    .bar-count {{ font-size: 10px; font-weight: 700; fill: {COLOR_INK}; }}',
        f'    .summary-line {{ font-size: 10.5px; font-style: italic; fill: {COLOR_SECONDARY}; }}',
        f'    .caption {{ font-size: 10px; fill: {COLOR_SECONDARY}; }}',
        f'    .caption-lead {{ font-size: 10px; font-weight: 700; fill: {COLOR_INK}; }}',
        f'    .italic {{ font-style: italic; }}',
        '  </style>',
        # White paper sheet with hairline border (clean on both light and dark viewers)
        f'  <rect x="0.5" y="0.5" width="{width - 1}" height="{height - 1}" '
        f'fill="{COLOR_BG}" stroke="{COLOR_SHEET_BORDER}" stroke-width="0.75"/>',
        # Header & top booktabs rule
        '  <text x="24" y="28" class="title">tlx vs. TLC Benchmark Performance</text>',
        f'  <text x="24" y="45" class="subtitle">Default mode (tlx check) · {_esc(instance)} · '
        '3 timed runs after warm-up · ratios &gt; 1× indicate faster wall time or lower peak RSS</text>',
        f'  <line x1="24" y1="54" x2="{width - 24}" y2="54" stroke="{COLOR_INK}" stroke-width="0.9"/>',
        # Subfigure (a) header & legend
        '  <text x="24" y="76" class="subfig">(a) Suite Medians &amp; IQR (TLC / tlx, log scale)</text>',
        f'  <rect x="24" y="88" width="11" height="9" fill="{COLOR_WALL}" stroke="{COLOR_INK}" stroke-width="0.65"/>',
        '  <text x="40" y="96" class="legend">Wall speedup</text>',
        f'  <rect x="120" y="88" width="11" height="9" fill="url(#pat-rss)" stroke="{COLOR_INK}" stroke-width="0.65"/>',
        '  <text x="136" y="96" class="legend">Peak RSS reduction</text>',
        f'  <line x1="252" y1="92.5" x2="274" y2="92.5" stroke="{COLOR_INK}" stroke-width="1.2"/>',
        f'  <line x1="252" y1="89.5" x2="252" y2="95.5" stroke="{COLOR_INK}" stroke-width="1.2"/>',
        f'  <line x1="274" y1="89.5" x2="274" y2="95.5" stroke="{COLOR_INK}" stroke-width="1.2"/>',
        f'  <circle cx="263" cy="92.5" r="2.3" fill="{COLOR_BG}" stroke="{COLOR_INK}" stroke-width="1.2"/>',
        '  <text x="280" y="96" class="legend">Median &amp; IQR (<tspan class="italic">p</tspan>25–<tspan class="italic">p</tspan>75)</text>',
    ]
    if layout['has_cold']:
        lines.extend([
            f'  <polygon points="29.5,103.8 33.7,108.0 29.5,112.2 25.3,108.0" fill="{COLOR_BG}" '
            f'stroke="{COLOR_WALL}" stroke-width="1.4"/>',
            '  <text x="40" y="111.5" class="legend">Cold-cache median</text>',
        ])
    return lines


def _render_cohort_axis(layout):
    """Subfigure (a) gridlines, ticks and open left/bottom spines."""
    lines = []
    plot_l_x0, plot_l_x1 = layout['plot_l_x0'], layout['plot_l_x1']
    plot_l_y0, plot_l_y1 = layout['plot_l_y0'], layout['plot_l_y1']
    for tick in layout['x_ticks']:
        tx = _x_log(tick, layout)
        is_left_spine = abs(tx - plot_l_x0) < 0.5
        is_parity = abs(tick - 1.0) < 1e-9
        if not is_left_spine:
            stroke = COLOR_PARITY if is_parity else COLOR_GRID
            dash = '3 2.5' if is_parity else '2 2'
            sw = '0.9' if is_parity else '0.7'
            lines.append(
                f'  <line x1="{tx:.1f}" y1="{plot_l_y0:.1f}" x2="{tx:.1f}" y2="{plot_l_y1:.1f}" '
                f'stroke="{stroke}" stroke-width="{sw}" stroke-dasharray="{dash}"/>'
            )
        lines.append(
            f'  <line x1="{tx:.1f}" y1="{plot_l_y1:.1f}" x2="{tx:.1f}" y2="{plot_l_y1 + 4.5:.1f}" '
            f'stroke="{COLOR_INK}" stroke-width="0.9"/>'
        )
        lines.append(
            f'  <text x="{tx:.1f}" y="{plot_l_y1 + 16.5:.1f}" text-anchor="middle" class="tick">{_fmt_tick(tick)}</text>'
        )
    for mt in layout['minor_ticks']:
        mx = _x_log(mt, layout)
        lines.append(
            f'  <line x1="{mx:.1f}" y1="{plot_l_y1:.1f}" x2="{mx:.1f}" y2="{plot_l_y1 + 2.5:.1f}" '
            f'stroke="{COLOR_INK}" stroke-width="0.65"/>'
        )
    # Open left & bottom spines for Subfigure (a).
    lines.extend([
        f'  <line x1="{plot_l_x0:.1f}" y1="{plot_l_y0:.1f}" x2="{plot_l_x0:.1f}" y2="{plot_l_y1:.1f}" '
        f'stroke="{COLOR_INK}" stroke-width="1"/>',
        f'  <line x1="{plot_l_x0:.1f}" y1="{plot_l_y1:.1f}" x2="{plot_l_x1:.1f}" y2="{plot_l_y1:.1f}" '
        f'stroke="{COLOR_INK}" stroke-width="1"/>',
        f'  <text x="{(plot_l_x0 + plot_l_x1) / 2:.1f}" y="{plot_l_y1 + 34:.1f}" '
        'text-anchor="middle" class="axis-title">TLC / tlx ratio (log scale; 1× = parity)</text>',
        f'  <text x="{layout["val_col_x"]:.1f}" y="{plot_l_y0 - 6:.1f}" text-anchor="end" class="cohort-meta">Median</text>',
    ])
    return lines


def _render_cohort_panel(layout):
    """Subfigure (a) cohort labels, median bars, IQR whiskers and values."""
    lines = []
    plot_l_x0, plot_l_x1 = layout['plot_l_x0'], layout['plot_l_x1']
    plot_l_y0, plot_l_y1 = layout['plot_l_y0'], layout['plot_l_y1']
    val_col_x = layout['val_col_x']
    bar_h, bar_gap = layout['bar_h'], layout['bar_gap']
    x_parity = layout['x_parity']
    for idx, stat in enumerate(layout['cohort_stats']):
        row_top = plot_l_y0 + idx * layout['row_step']
        row_mid = row_top + layout['row_step'] / 2.0
        if idx > 0:
            lines.append(
                f'  <line x1="{plot_l_x0:.1f}" y1="{row_top:.1f}" x2="{plot_l_x1:.1f}" y2="{row_top:.1f}" '
                f'stroke="{COLOR_GRID}" stroke-width="0.6"/>'
            )

        # Right-aligned cohort label adjacent to the Y spine.
        lines.append(
            f'  <line x1="{plot_l_x0 - 4.0:.1f}" y1="{row_mid:.1f}" x2="{plot_l_x0:.1f}" y2="{row_mid:.1f}" '
            f'stroke="{COLOR_INK}" stroke-width="0.8"/>'
        )
        lines.append(
            f'  <text x="{plot_l_x0 - 8.0:.1f}" y="{row_mid - 2.5:.1f}" text-anchor="end" '
            f'class="cohort-name">{_esc(stat["label"])}</text>'
        )
        lines.append(
            f'  <text x="{plot_l_x0 - 8.0:.1f}" y="{row_mid + 10.5:.1f}" text-anchor="end" '
            f'class="cohort-meta"><tspan class="italic">n</tspan> = {stat["count"]} ({stat["reduced"]} state-reduced)</text>'
        )

        # Wall bar (upper, solid navy) and Peak RSS bar (lower, hatched sage).
        series = (
            (stat['wall'], row_mid - bar_gap / 2.0 - bar_h, COLOR_WALL, 'val-wall'),
            (stat['rss'], row_mid + bar_gap / 2.0, 'url(#pat-rss)', 'val-rss'),
        )
        for triple, by, fill, val_cls in series:
            cy = by + bar_h / 2.0
            if triple is None:
                lines.append(
                    f'  <text x="{val_col_x:.1f}" y="{cy + 3.5:.1f}" text-anchor="end" class="{val_cls}">—</text>'
                )
                continue
            q1, med, q3 = triple
            x_med = _x_log(med, layout)
            bx = min(x_parity, x_med)
            bw = max(2.0, abs(x_med - x_parity))
            lines.append(
                f'  <rect x="{bx:.1f}" y="{by:.1f}" width="{bw:.1f}" height="{bar_h:.1f}" '
                f'fill="{fill}" stroke="{COLOR_INK}" stroke-width="0.65"/>'
            )
            if q3 > q1:
                x_q1 = _x_log(q1, layout)
                x_q3 = _x_log(q3, layout)
                lines.append(
                    f'  <line x1="{x_q1:.1f}" y1="{cy:.1f}" x2="{x_q3:.1f}" y2="{cy:.1f}" '
                    f'stroke="{COLOR_INK}" stroke-width="1.2"/>'
                )
                lines.append(
                    f'  <line x1="{x_q1:.1f}" y1="{cy - 3.2:.1f}" x2="{x_q1:.1f}" y2="{cy + 3.2:.1f}" '
                    f'stroke="{COLOR_INK}" stroke-width="1.2"/>'
                )
                lines.append(
                    f'  <line x1="{x_q3:.1f}" y1="{cy - 3.2:.1f}" x2="{x_q3:.1f}" y2="{cy + 3.2:.1f}" '
                    f'stroke="{COLOR_INK}" stroke-width="1.2"/>'
                )
            lines.append(
                f'  <circle cx="{x_med:.1f}" cy="{cy:.1f}" r="2.4" fill="{COLOR_BG}" '
                f'stroke="{COLOR_INK}" stroke-width="1.2"/>'
            )
            cold_med = stat['cold_wall'] if val_cls == 'val-wall' else None
            if cold_med is not None:
                x_cold = _x_log(cold_med, layout)
                d = 4.2
                pts = (f'{x_cold:.1f},{cy - d:.1f} {x_cold + d:.1f},{cy:.1f} '
                       f'{x_cold:.1f},{cy + d:.1f} {x_cold - d:.1f},{cy:.1f}')
                lines.append(
                    f'  <polygon points="{pts}" fill="{COLOR_BG}" stroke="{COLOR_WALL}" stroke-width="1.4"/>'
                )
                lines.append(
                    f'  <text x="{val_col_x:.1f}" y="{cy + 3.5:.1f}" text-anchor="end" class="{val_cls}">'
                    f'{_fmt_ratio(med)}<tspan class="cohort-meta"> (cold {_fmt_ratio(cold_med)})</tspan></text>'
                )
            else:
                lines.append(
                    f'  <text x="{val_col_x:.1f}" y="{cy + 3.5:.1f}" text-anchor="end" class="{val_cls}">{_fmt_ratio(med)}</text>'
                )
    return lines


def _render_distribution_header_and_axis(layout):
    """Subfigure (b) header, legend, summary line, gridlines and parity divider."""
    lines = []
    dist_walls = layout['dist_walls']
    faster_count = layout['faster_count']
    faster_pct = (100.0 * faster_count / len(dist_walls)) if dist_walls else 0.0
    rss_summary = f' · {_fmt_ratio(layout["dist_med_rss"])} RSS' if layout['dist_med_rss'] is not None else ''
    summary_text = (
        f'Median {_fmt_ratio(layout["dist_med_wall"])} wall{rss_summary} · '
        f'{faster_count}/{len(dist_walls)} ({faster_pct:.1f}%) faster than TLC'
    )
    lines.extend([
        f'  <text x="504" y="76" class="subfig">(b) {_esc(layout["dist_title"])} Speedup Distribution '
        f'(<tspan class="italic">n</tspan> = {len(layout["dist_entries"])})</text>',
        f'  <rect x="504" y="88" width="11" height="9" fill="{COLOR_WALL}" stroke="{COLOR_INK}" stroke-width="0.65"/>',
        f'  <text x="520" y="96" class="legend">Full state space ({layout["unreduced_total"]})</text>',
        f'  <rect x="660" y="88" width="11" height="9" fill="url(#pat-opt)" stroke="{COLOR_INK}" stroke-width="0.65"/>',
        f'  <text x="676" y="96" class="legend">State-space reduction ({layout["reduced_total"]})</text>',
        f'  <text x="504" y="116" class="summary-line">{_esc(summary_text)}</text>',
    ])

    # Subfigure (b) horizontal gridlines & outward Y ticks.
    plot_r_x0, plot_r_x1 = layout['plot_r_x0'], layout['plot_r_x1']
    plot_r_y0, plot_r_y1 = layout['plot_r_y0'], layout['plot_r_y1']
    for tick in range(0, layout['y_max'] + 1, layout['y_step']):
        ty = _y_count(tick, layout)
        if tick > 0:
            lines.append(
                f'  <line x1="{plot_r_x0:.1f}" y1="{ty:.1f}" x2="{plot_r_x1:.1f}" y2="{ty:.1f}" '
                f'stroke="{COLOR_GRID}" stroke-width="0.7" stroke-dasharray="2 2"/>'
            )
        lines.append(
            f'  <line x1="{plot_r_x0 - 4.5:.1f}" y1="{ty:.1f}" x2="{plot_r_x0:.1f}" y2="{ty:.1f}" '
            f'stroke="{COLOR_INK}" stroke-width="0.9"/>'
        )
        lines.append(
            f'  <text x="{plot_r_x0 - 8.0:.1f}" y="{ty + 3.5:.1f}" text-anchor="end" class="tick">{tick}</text>'
        )

    # Parity divider between <1x (bucket 0) and 1-2x (bucket 1).
    div_x = layout['div_x']
    lines.extend([
        f'  <line x1="{div_x:.1f}" y1="{plot_r_y0:.1f}" x2="{div_x:.1f}" y2="{plot_r_y1:.1f}" '
        f'stroke="{COLOR_PARITY}" stroke-width="0.95" stroke-dasharray="3 2.5"/>',
        f'  <text x="{div_x - 5:.1f}" y="{plot_r_y0 + 11:.1f}" text-anchor="end" class="tick italic">slower</text>',
        f'  <text x="{div_x + 5:.1f}" y="{plot_r_y0 + 11:.1f}" text-anchor="start" class="tick italic">faster →</text>',
    ])
    return lines


def _render_distribution_bars(layout):
    """Subfigure (b) stacked histogram bars, counts and bucket labels."""
    lines = []
    plot_r_x0 = layout['plot_r_x0']
    plot_r_y1 = layout['plot_r_y1']
    for idx, (label, unred, red, total) in enumerate(layout['buckets']):
        cx = plot_r_x0 + (idx + 0.5) * layout['slot_w']
        bx = cx - layout['hist_bar_w'] / 2.0
        if unred > 0:
            y_unred = _y_count(unred, layout)
            h_unred = plot_r_y1 - y_unred
            lines.append(
                f'  <rect x="{bx:.1f}" y="{y_unred:.1f}" width="{layout["hist_bar_w"]:.1f}" height="{h_unred:.1f}" '
                f'fill="{COLOR_WALL}" stroke="{COLOR_INK}" stroke-width="0.65"/>'
            )
        if red > 0:
            y_top = _y_count(total, layout)
            y_mid = _y_count(unred, layout)
            h_red = y_mid - y_top
            lines.append(
                f'  <rect x="{bx:.1f}" y="{y_top:.1f}" width="{layout["hist_bar_w"]:.1f}" height="{h_red:.1f}" '
                f'fill="url(#pat-opt)" stroke="{COLOR_INK}" stroke-width="0.65"/>'
            )
        if total > 0:
            lines.append(
                f'  <text x="{cx:.1f}" y="{_y_count(total, layout) - 5:.1f}" text-anchor="middle" class="bar-count">{total}</text>'
            )
        lines.append(
            f'  <line x1="{cx:.1f}" y1="{plot_r_y1:.1f}" x2="{cx:.1f}" y2="{plot_r_y1 + 4.0:.1f}" '
            f'stroke="{COLOR_INK}" stroke-width="0.8"/>'
        )
        lines.append(
            f'  <text x="{cx:.1f}" y="{plot_r_y1 + 16.5:.1f}" text-anchor="middle" class="tick">{_esc(label)}</text>'
        )
    return lines


def _render_footer(layout):
    """Subfigure (b) spines and axis titles, caption and generation footer."""
    plot_r_x0, plot_r_x1 = layout['plot_r_x0'], layout['plot_r_x1']
    plot_r_y0, plot_r_y1 = layout['plot_r_y0'], layout['plot_r_y1']
    y_mid_r = (plot_r_y0 + plot_r_y1) / 2.0
    width = layout['width']
    lines = [
        f'  <line x1="{plot_r_x0:.1f}" y1="{plot_r_y0:.1f}" x2="{plot_r_x0:.1f}" y2="{plot_r_y1:.1f}" '
        f'stroke="{COLOR_INK}" stroke-width="1"/>',
        f'  <line x1="{plot_r_x0:.1f}" y1="{plot_r_y1:.1f}" x2="{plot_r_x1:.1f}" y2="{plot_r_y1:.1f}" '
        f'stroke="{COLOR_INK}" stroke-width="1"/>',
        f'  <text x="514" y="{y_mid_r:.1f}" text-anchor="middle" '
        f'transform="rotate(-90 514 {y_mid_r:.1f})" class="axis-title">Configurations</text>',
        f'  <text x="{(plot_r_x0 + plot_r_x1) / 2:.1f}" y="{plot_r_y1 + 34:.1f}" '
        'text-anchor="middle" class="axis-title">TLC / tlx wall-time speedup bucket</text>',
        # Bottom booktabs rule & academic figure caption
        f'  <line x1="24" y1="420" x2="{width - 24}" y2="420" stroke="{COLOR_INK}" stroke-width="0.7"/>',
        '  <text x="24" y="438" class="caption"><tspan class="caption-lead">Note.</tspan> '
        'Each suite pairs 1w and 16w over identical matched models; “state-reduced” marks runs with '
        'automatic state-space reduction (e.g., symmetry).</text>',
    ]
    has_reduction_skew = layout['has_reduction_skew']
    if has_reduction_skew:
        lines.append(
            '  <text x="24" y="454" class="caption">Differences in 1w vs. 16w state-reduced counts '
            'reflect store revisions before vs. after Lean-certificate symmetry gating.</text>'
        )
    gen_y = 470 if has_reduction_skew else 454
    lines.extend([
        f'  <text x="24" y="{gen_y}" class="caption">Generated deterministically by '
        '<tspan class="mono">python3 scripts/bench.py report</tspan> from '
        '<tspan class="mono">bench/records/</tspan> — see '
        '<tspan class="mono">docs/performance.md</tspan> for per-model evidence and exclusions.</text>',
        '</svg>',
        '',
    ])
    return lines


def render_svg(groups, *, cold_groups=None):
    """Render a deterministic scholarly-paper-style SVG chart from summary groups.

    `groups` maps `(category, instance, mode, workers)` to a sequence of dicts:
    `{'model': str, 'wall_ratio': float, 'rss_ratio': float | None, 'reduced': bool}`.
    Optional `cold_groups` uses the same key/value shape for cold-cache `default`
    runs; when `None` or empty, output is byte-for-byte identical to warm-only.
    Returns `None` when no matched instance data exists.
    """
    layout = _chart_layout(groups, cold_groups)
    if layout is None:
        return None
    lines = []
    lines += _render_defs_and_header(layout)
    lines += _render_cohort_axis(layout)
    lines += _render_cohort_panel(layout)
    lines += _render_distribution_header_and_axis(layout)
    lines += _render_distribution_bars(layout)
    lines += _render_footer(layout)
    return '\n'.join(lines)
