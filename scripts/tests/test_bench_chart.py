"""Tests for deterministic SVG benchmark chart generation and verification."""

import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from benchmarking import bench_records as br, performance_doc
from benchmarking import chart
from benchmarking import records as store

ROOT = Path(__file__).resolve().parents[2]


def _make_pair(model, *, mode='default', workers=1, category=('corpus',),
               tlx_wall=1.0, tlc_wall=10.0, tlx_rss=20.0, tlc_rss=140.0,
               instance='SA5.4XLARGE32', optimizations=None):
    tlc_header = {'date': '2026-10-11', 'machine': f'x86_64, tencent {instance}', 'tlc_version': '1813307'}
    tlx_header = {'commit': '43db1060d0b4', 'date': '2026-11-28', 'machine': f'x86_64, tencent {instance}'}
    tc = store.normalize(
        tlc_header,
        {'model': model, 'mode': 'tlc', 'workers': workers, 'wall_s': tlc_wall,
         'cpu_s': tlc_wall, 'maxrss_mib': tlc_rss, 'result': 'success', 'distinct': 100},
        'bench/history/tlc.json', f'/{model}/{workers}w',
    )
    tc['tool'] = 'tlc'
    tc['revision'] = None
    sample = {'wall_s': tlx_wall, 'cpu_s': tlx_wall, 'maxrss_mib': tlx_rss, 'result': 'success'}
    if optimizations is not None:
        sample['optimizations'] = list(optimizations)
    tx = store.normalize(
        tlx_header,
        {'model': model, 'mode': mode, 'workers': workers, 'walls': [tlx_wall] * 3,
         'cpu': [tlx_wall] * 3, 'samples': [sample] * 3, 'result': 'success',
         'distinct': 100 if mode != 'default' else 50},
        'bench/history/tlx.json', f'/{model}/{mode}/{workers}w',
    )
    tx['category'] = list(category)
    tx['baseline'] = tc['id']
    return tx, tc


class BenchmarkChartTest(unittest.TestCase):
    def test_empty_or_unmatched_records_produce_no_chart(self):
        self.assertIsNone(chart.render_svg({}))
        tx, _ = _make_pair('M1')
        tx['baseline'] = None
        self.assertIsNone(performance_doc.render_chart([tx]))

    def test_render_svg_is_valid_xml_deterministic_and_pairs_1w_16w_identically(self):
        rows = []
        specs = [
            ('SlowModel', 2.0, 1.0, 20.0, 10.0, []),
            ('MidModel', 1.0, 4.0, 20.0, 100.0, []),
            ('ReducedModel', 1.0, 8.0, 10.0, 100.0, ['symmetry Permutations(N)']),
            ('FastModel', 1.0, 20.0, 10.0, 150.0, []),
        ]
        for model, tw, cw, tr, cr, opts in specs:
            rows.extend(_make_pair(model, mode='default', workers=1, category=('corpus',),
                                   tlx_wall=tw, tlc_wall=cw, tlx_rss=tr, tlc_rss=cr,
                                   optimizations=opts))
            rows.extend(_make_pair(model, mode='default', workers=16, category=('corpus', 'scaling'),
                                   tlx_wall=tw * 0.5, tlc_wall=cw * 0.5, tlx_rss=tr * 1.2, tlc_rss=cr,
                                   optimizations=opts))
        rows.extend(_make_pair('OneWorkerOnlyModel', mode='default', workers=1, category=('corpus',),
                               tlx_wall=1.0, tlc_wall=50.0, tlx_rss=10.0, tlc_rss=100.0,
                               optimizations=[]))
        rows.extend(_make_pair('CompModel', mode='compile', workers=16, category=('compiled', 'scaling'),
                               tlx_wall=0.5, tlc_wall=6.0, tlx_rss=30.0, tlc_rss=240.0,
                               optimizations=[]))

        first = performance_doc.render_chart(rows)
        second = performance_doc.render_chart(list(reversed(rows)))
        self.assertIsNotNone(first)
        self.assertEqual(first, second, 'chart rendering must be deterministic')
        root_elem = ET.fromstring(first)
        self.assertTrue(root_elem.tag.endswith('svg'))
        self.assertIn('SA5.4XLARGE32', first)
        self.assertIn('TLA+ Examples 1w', first)
        self.assertIn('TLA+ Examples 16w', first)
        self.assertNotIn('Compiled', first)
        self.assertIn('n</tspan> = 4 (1 state-reduced)', first)
        self.assertIn('Full state space (3)', first)
        self.assertIn('State-space reduction (1)', first)
        self.assertIn('3/4 (75.0%) faster than TLC', first)
        self.assertNotIn('Lean-certificate symmetry gating', first)

    def test_generate_and_check_enforce_chart_sync_and_stale_cleanup(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'bench').mkdir()
            (root / 'bench/suite.json').write_text(json.dumps({'version': 1, 'models': []}))
            (root / 'bench/report-policy.json').write_text(json.dumps({'stale_after_revisions': 20, 'ages': {}}))
            tx, tc = _make_pair('M1')
            store.realign_store([tx, tc], root)
            report = br.generate(root)
            chart_path = root / performance_doc.CHART_PATH
            self.assertTrue(chart_path.is_file())
            self.assertIn('![tlx vs. TLC benchmark summary](assets/performance.svg)', report)
            self.assertEqual(br.check(root, sources=False), [])

            original = chart_path.read_text()
            chart_path.write_text(original + '<!-- edited -->\n')
            problems = br.check(root, sources=False)
            self.assertTrue(any('performance chart differs' in p for p in problems), problems)

            tx['baseline'] = None
            store.realign_store([tx], root)
            (root / 'docs/performance.md').write_text(performance_doc.render([tx], {'models': []}, ages={}))
            problems = br.check(root, sources=False)
            self.assertTrue(any('stale performance chart' in p for p in problems), problems)
            br.generate(root)
            self.assertFalse(chart_path.exists())
            self.assertEqual(br.check(root, sources=False), [])

    def test_committed_chart_is_valid_xml_with_expected_headline_medians(self):
        chart_path = ROOT / performance_doc.CHART_PATH
        self.assertTrue(chart_path.is_file(), f'missing {performance_doc.CHART_PATH}')
        committed = chart_path.read_text(encoding='utf-8')
        root_elem = ET.fromstring(committed)
        self.assertTrue(root_elem.tag.endswith('svg'))
        for token in (
            'SA5.4XLARGE32', 'TLA+ Examples 1w', 'TLA+ Examples 16w',
            'Industrial Specs 1w', 'Industrial Specs 16w',
            'Full state space (', 'State-space reduction (',
            'serif', 'id="pat-rss"', 'id="pat-opt"', '(a) ', '(b) ',
        ):
            self.assertIn(token, committed)
        ratios = re.findall(r'class="val-(?:wall|rss)">([^<]+)(?:<tspan[^>]*>[^<]*</tspan>)?</text>', committed)
        self.assertEqual(len(ratios), 8, f'expected 8 wall/RSS medians in {performance_doc.CHART_PATH}, got {ratios}')
        cold_ratios = re.findall(r'class="val-wall">[^<]+<tspan[^>]*>\s*\(cold ([^)]+)\)</tspan></text>', committed)
        self.assertEqual(len(cold_ratios), 4, f'expected 4 cold wall medians in {performance_doc.CHART_PATH}, got {cold_ratios}')
        readme = (ROOT / 'README.md').read_text(encoding='utf-8')
        self.assertIn('(docs/assets/performance.svg)', readme, 'README.md must embed the benchmark chart')
        self.assertIn('(docs/performance.md)', readme, 'README.md must link the performance report')
        self.assertNotIn('| Cohort (`SA5.4XLARGE32`) |', readme, 'README.md must not duplicate the generated summary table')
        self.assertNotIn('Compiled', committed)
        self.assertNotIn('Recorded optimization', committed)
        self.assertNotIn('opt.)', committed)

    def test_render_svg_cold_groups_optional_and_byte_identical_when_absent(self):
        groups = {
            ('corpus', 'SA5.4XLARGE32', 'default', 1): [
                {'model': 'A/One', 'wall_ratio': 10.0, 'rss_ratio': 5.0, 'reduced': False},
                {'model': 'B/Two', 'wall_ratio': 20.0, 'rss_ratio': 6.0, 'reduced': False},
            ],
            ('corpus', 'SA5.4XLARGE32', 'default', 16): [
                {'model': 'A/One', 'wall_ratio': 8.0, 'rss_ratio': 4.0, 'reduced': False},
                {'model': 'B/Two', 'wall_ratio': 16.0, 'rss_ratio': 5.0, 'reduced': False},
            ],
        }
        warm_only = chart.render_svg(groups)
        self.assertEqual(warm_only, chart.render_svg(groups, cold_groups=None))
        self.assertEqual(warm_only, chart.render_svg(groups, cold_groups={}))
        self.assertNotIn('Cold-cache median', warm_only)

        cold_groups = {
            ('corpus', 'SA5.4XLARGE32', 'default', 1): [
                {'model': 'A/One', 'wall_ratio': 6.0, 'rss_ratio': 5.0, 'reduced': False},
                {'model': 'B/Two', 'wall_ratio': 12.0, 'rss_ratio': 6.0, 'reduced': False},
                # Unmatched 1w-only cold entry must not skew the paired 1w/16w cohort median.
                {'model': 'C/Only1w', 'wall_ratio': 100.0, 'rss_ratio': 6.0, 'reduced': False},
            ],
        }
        with_cold = chart.render_svg(groups, cold_groups=cold_groups)
        root_elem = ET.fromstring(with_cold)
        self.assertTrue(root_elem.tag.endswith('svg'))
        self.assertIn('Cold-cache median', with_cold)
        self.assertIn('<polygon ', with_cold)
        self.assertIn('(cold 9.00×)', with_cold)


if __name__ == '__main__':
    unittest.main()
