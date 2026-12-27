"""Coverage guarantees for deliberately heterogeneous fuzz cases."""
import math
import random
import re
import unittest

from modelcheck.fuzz_expr import (generation as fx_generation, hetero as fx_hetero,
                                  node as fx_node, shrink as fx_shrink)
from modelcheck.fuzz_spec import (model as fs_model, generation as fs_generation,
                                  judgment as fs_judgment, render as fs_render, shapes as fs_shapes)


OPERATORS = {'cup', 'cap', 'difference', 'subseteq', 'in', 'SUBSET', 'UNION',
             'Cardinality', 'CHOOSE', 'application', 'DOMAIN', 'builder', 'map', 'EXCEPT'}
KINDS = {'rec', 'tup', 'set', 'fcn', 'str', 'int', 'mv'}


class HeterogeneousCoverage(unittest.TestCase):
    def test_expression_quota_and_operator_and_kind_coverage(self):
        for seed in (1, 17, 2026):
            g = fx_generation.Gen(random.Random(seed))
            cases = [g.top() for _ in range(240)]
            mixed = [n for n in cases if n.tag.startswith('heterogeneous:')]
            self.assertEqual(len(mixed), 60)
            self.assertEqual({n.tag.split(':')[1] for n in mixed}, OPERATORS)
            kinds = {k.ty[0] for n in mixed for k in fx_shrink.descendants(n) if k.tag == 'heterogeneous-element'}
            self.assertEqual(kinds, KINDS)
            for n in mixed:
                self.assertEqual(fx_node.node_from_json(n.to_json()).render(), n.render())
                fx_shrink.shrink_candidates(n, random.Random(seed))

    def test_every_operator_reaches_every_kind_pair(self):
        g = fx_generation.Gen(random.Random(4))
        seen = {op: set() for op in OPERATORS}
        tokens = {'cup': r'\cup', 'cap': r'\cap', 'difference': ' \\ ',
                  'subseteq': r'\subseteq', 'in': r'\in', 'SUBSET': 'SUBSET',
                  'UNION': 'UNION', 'Cardinality': 'Cardinality', 'CHOOSE': 'CHOOSE',
                  'application': ')[', 'DOMAIN': 'DOMAIN', 'builder': '{h \\in',
                  'map': '[h] : h \\in', 'EXCEPT': 'EXCEPT'}
        for i in range(14 * 21):
            n, inputs = fx_hetero.heterogeneous(g, i)
            op = n.tag.split(':')[1]
            self.assertIn(tokens[op], n.render())
            kinds = frozenset(k.ty[0] for k in fx_shrink.descendants(n) if k.tag == 'heterogeneous-element')
            self.assertEqual(len(kinds), 2, n.render())
            seen[op].add(kinds)
            self.assertEqual(len({k.ty[0] for k in inputs['vF'].kids}), 2)
        self.assertTrue(all(len(pairs) == 21 for pairs in seen.values()), seen)

    def test_spec_quota_state_storage_and_operator_coverage(self):
        specs = [fs_generation.SpecGen(17, i).spec() for i in range(240)]
        mixed = [s for s in specs if s.features.get('heterogeneous')]
        self.assertEqual(len(mixed), 60)
        self.assertEqual({s.features['heterogeneous'] for s in mixed}, OPERATORS)
        for s in mixed:
            self.assertEqual(len(s.features['heterogeneous_kinds']), 2, s.name)
            tla, cfg = fs_render.render(s)
            if 'vS' in dict(s.vars):
                self.assertIn('vS = {', tla)
                self.assertIn('vF = (', tla)
            else:
                self.assertIn('vLeft = ', tla)
                self.assertTrue({'vLeft', 'vRight'} <= s.actions[0].updates['r'][1].free)
            self.assertIn("pc' = 1", tla)
            self.assertIn("r' = ", tla)
            self.assertIn('pc = 0', tla)
            self.assertFalse(s.ok_guards)
            self.assertLessEqual(math.prod(fs_shapes.size(t) for _, t in s.vars), fs_model.UNIVERSE_CAP)
            self.assertEqual(fs_render.render(fs_generation.SpecGen(17, int(s.name.split('_')[1])).spec()), (tla, cfg))



class DedicatedProbes(unittest.TestCase):
    """The infinite-domain set and poisoned-fold families (#473, #467).

    Both own a slot of the index stream next to the heterogeneous quota, so a
    bounded seeded sweep reaches every variant without changing the ordinary
    random stream (CODE-14).
    """

    INFINITE = {
        'is_finite_set_int_fn', 'is_finite_set_nat_fn', 'is_finite_set_atoms',
        'is_finite_set_union_rhs', 'is_finite_set_union_lhs', 'is_finite_set_wide_intervals',
        'is_finite_set_cross_empty', 'member_union_lhs', 'cardinality_int_fn', 'tostring_int_fn',
    }

    def sweep(self, seed, n=360):
        g = fx_generation.Gen(random.Random(seed))
        return [g.top() for _ in range(n)]

    def test_expression_quotas_and_slots_are_exact(self):
        for seed in (1, 17, 2026):
            g = fx_generation.Gen(random.Random(seed))
            n = 360
            cases = [g.top() for _ in range(n)]
            infinite = [x for x in cases if x.tag.startswith('infinite_fn_isfiniteset:')]
            folds = [x for x in cases if x.tag.startswith('nested_poisoned_fold:')]
            self.assertEqual((len(infinite), len(folds)), (12, 12), seed)
            expected = {}
            for i in range(n):
                if i % fx_hetero.ADVERSARIAL_EVERY != fx_hetero.ADVERSARIAL_OFFSET:
                    continue
                slot = (i - fx_hetero.ADVERSARIAL_OFFSET) // fx_hetero.ADVERSARIAL_EVERY
                family = fx_generation.EXPR_PROBE_FAMILIES[slot % len(fx_generation.EXPR_PROBE_FAMILIES)]
                expected.setdefault(family, set()).add(i)
            self.assertEqual({i for i, x in enumerate(cases) if x.tag.startswith('infinite_fn_isfiniteset:')},
                             expected['infinite'], seed)
            self.assertEqual({i for i, x in enumerate(cases) if x.tag.startswith('nested_poisoned_fold:')},
                             expected['poison'], seed)

    def test_infinite_probes_cover_every_variant(self):
        for seed in (1, 17):
            infinite = [n for n in self.sweep(seed) if n.tag.startswith('infinite_fn_isfiniteset:')]
            self.assertEqual({n.tag.split(':')[1] for n in infinite}, self.INFINITE, seed)
            for n in infinite:
                text = n.render()
                self.assertTrue(any(w in text for w in ('IsFiniteSet(', 'Cardinality(', 'ToString(', 'm1 \\in ')), text)
                if ':is_finite_set_' in n.tag or n.tag.endswith('member_union_lhs'):
                    self.assertIn('IsFiniteSet(' if n.tag.split(':')[1].startswith('is_finite_set') else 'm1 \\in ', text)
                self.assertFalse(n.lit)
                self.assertEqual(fx_node.node_from_json(n.to_json()).render(), text)
                fx_shrink.shrink_candidates(n, random.Random(seed))

    def test_infinite_specs_render_the_literal_in_next(self):
        specs = [fs_generation.SpecGen(17, i).spec() for i in range(180)]
        probes = [s for s in specs if s.features.get('infinite_fn_isfiniteset')]
        self.assertGreaterEqual(len(probes), 1)
        for s in probes:
            tla, cfg = fs_render.render(s)
            self.assertIn("r' = ", tla, s.name)
            self.assertIn('pc = 0', tla, s.name)
            self.assertIn('SPECIFICATION Spec', cfg)
            self.assertEqual(tla.count('('), tla.count(')'), s.name)

    def test_poisoned_fold_chains_cover_forms_depths_and_keep_failing(self):
        for seed in (1, 17):
            folds = [n for n in self.sweep(seed) if n.tag.startswith('nested_poisoned_fold:')]
            self.assertEqual({n.tag.split(':')[1] for n in folds}, set(fx_hetero.POISON_FORMS), seed)
            for n in folds:
                text = n.render()
                self.assertIn('(1 \\div 0)', text)
                self.assertTrue(any(f'{f}(' in text for f in ('FoldSet', 'FoldLeft', 'FoldRight', 'FoldSeq', 'Loop')), text)
                bound = [name for pair in re.findall(r'LAMBDA (\w+), (\w+)', text) for name in pair]
                bound += re.findall(r'LET RECURSIVE (\w+)\(_, _\) \1\((\w+), (\w+)\)', text)[0][1:] if 'LET RECURSIVE' in text else []
                self.assertEqual(len(bound), len(set(bound)), text)
                self.assertEqual(fx_node.node_from_json(n.to_json()).render(), text)
                fx_shrink.shrink_candidates(n, random.Random(seed))

    def test_poisoned_fold_specs_cover_every_action_context(self):
        specs = [fs_generation.SpecGen(17, i).spec() for i in range(300)]
        folds = [s for s in specs if s.features.get('nested_poisoned_fold')]
        self.assertGreaterEqual(len(folds), 4)
        self.assertEqual({s.features['nested_poisoned_fold'].split(':')[0] for s in folds},
                         set(fs_generation.POISON_SURFACES))
        for s in folds:
            tla, _ = fs_render.render(s)
            self.assertIn('ApaFoldSet', tla, s.name)
            self.assertEqual(tla.count('('), tla.count(')'), s.name)
            self.assertEqual(tla.count('['), tla.count(']'), s.name)


class RecentExpressionTemplates(unittest.TestCase):
    """The recent optimization-surface expression templates are deterministic."""

    TEMPLATES = {
        "template:multi_bound_set_map": ("{(x + y) : x \\in 1..2, y \\in 1..2}",),
        "template:multi_bound_function": ("[x \\in 1..2, y \\in 1..2 |-> (x + y)]",),
        "template:tuple_binder": ("(\\E <<x, y>> \\in ((1..2) \\X (1..2)) : (x + y) = 3)",),
        "template:subset_witness": ("\\E x \\in SUBSET {e \\in 1..2 : e >= 1}", "x = {1}"),
        "template:subset_complement": ("\\E x \\in SUBSET {e \\in 1..3 : e # 2}",
                                       "{1, 3} = {e \\in 1..3 : e # 2} \\ x"),
        "template:extremum_choose": ("(CHOOSE x \\in 1..3 : \\A y \\in 1..3 : (x >= y))",),
        "template:small_sets": ("SUBSET {1, 2, 3}",),
    }

    def test_templates_emitted_deterministically_across_seeds(self):
        for seed in range(0, 201):
            g = fx_generation.Gen(random.Random(seed))
            seen = {}
            for _ in range(87):
                n = g.top()
                if n.tag.startswith("template:"):
                    seen.setdefault(n.tag, n)
            self.assertEqual(set(seen), set(self.TEMPLATES), seed)
            for tag, node in seen.items():
                text = node.render()
                for token in self.TEMPLATES[tag]:
                    self.assertIn(token, text, (seed, tag))
                self.assertEqual(fx_node.node_from_json(node.to_json()).render(), text)
                self.assertEqual(text.count("("), text.count(")"), tag)
                self.assertEqual(text.count("["), text.count("]"), tag)
                self.assertEqual(text.count("{"), text.count("}"), tag)
            one = fx_generation.Gen(random.Random(seed))
            two = fx_generation.Gen(random.Random(seed))
            self.assertEqual([one.top().to_json() for _ in range(87)],
                             [two.top().to_json() for _ in range(87)], seed)


class KnownUnionSizeDefect(unittest.TestCase):
    """D-38: TLC sizes an infinite-domain function inside a union; tlx answers TRUE."""

    ERROR = 'Attempted to compute the number of elements in the overridden value Int.'
    NODE = {'t': ['bool'], 'p': [], 'k': [], 'b': [], 'l': True, 'r': [],
            'g': 'infinite_fn_isfiniteset:is_finite_set_union_rhs'}

    def finding(self, **kw):
        return {'layer': 'interp-vs-tlc', 'kind': 'error-vs-value', 'node': self.NODE,
                'tlc': ('err', self.ERROR), 'tlx': ('ok', 'TRUE'), **kw}

    def test_the_union_probe_error_value_pair_is_known(self):
        for tag in fx_hetero.UNION_PROBES:
            self.assertEqual(fx_hetero.known_expression(self.finding(node={**self.NODE, 'g': tag})), 'tlc-union-size-defect')
            self.assertIn('D-38', fx_hetero.HETERO_OPEN['tlc-union-size-defect'])

    def test_any_other_verdict_or_probe_still_surfaces(self):
        for changed in ({'tlx': ('ok', 'FALSE')}, {'tlx': ('err', self.ERROR)},
                        {'tlc': ('err', 'Attempted to compare integer with non-integer: "a"')},
                        {'layer': 'compile-vs-interp', 'kind': 'state'},
                        {'node': {**self.NODE, 'g': 'infinite_fn_isfiniteset:is_finite_set_int_fn'}},
                        {'node': {**self.NODE, 'g': 'heterogeneous:cup'}},
                        {'node': {'t': ['bool'], 'p': [], 'k': []}}):
            self.assertIsNone(fx_hetero.known_expression(self.finding(**changed)), changed)

    def test_the_tag_survives_the_finding_json(self):
        node = fx_node.node_from_json(self.finding()['node'])
        self.assertEqual(node.tag, 'infinite_fn_isfiniteset:is_finite_set_union_rhs')
        self.assertEqual(fx_node.node_from_json(node.to_json()).tag, node.tag)


class KnownHeterogeneousFailures(unittest.TestCase):
    def test_only_documented_function_defects_are_expected(self):
        want = {'result': 'error', 'distinct': 1, 'generated': 1, 'depth': 1}
        got = {'result': 'success', 'distinct': 2, 'generated': 2, 'depth': 2}
        classify = lambda **kw: fs_judgment.heterogeneous_issue(
            want, kw.get('got', got), 'interp', 'difference', kw.get('diffs', ['result']),
            kw.get('message', 'Attempted to compare record:'), '', kw.get('kinds', ['rec', 'tup']))
        self.assertEqual(classify(), 'heterogeneous-function-comparison-defect')
        for args in ({'message': 'division by zero'}, {'kinds': ['rec', 'set']},
                     {'kinds': ['rec', 'rec']}, {'kinds': []}, {'diffs': ['paranoid']}, {'got': {'result': 'timeout'}}):
            self.assertIsNone(classify(**args))

    def test_compiled_disagreements_are_no_longer_expected(self):
        f = {'layer': 'compile-vs-interp', 'kind': 'state',
             'problem': 'paranoid: the interpreter fails (Attempted to compare the set x) but compiled code gives true',
             'node': {'t': ['set', ['mixed'], 2], 'k': []}}
        self.assertIsNone(fx_hetero.known_expression(f))

    def test_expression_defect_requires_function_operands(self):
        node = {'t': ['set', ['mixed'], 2], 'p': ['{', 0, ', ', 1, '}'],
                'k': [{'t': ['rec', []]}, {'t': ['tup', []]}]}
        f = {'layer': 'interp-vs-tlc', 'kind': 'error-vs-value', 'node': node,
             'tlc': ['err', 'Attempted to compare record: r with non-record f'], 'tlx': ['ok', '{}']}
        self.assertEqual(fx_hetero.known_expression(f), 'heterogeneous-function-comparison-defect')
        for changed in ({'tlx': ['err', 'division by zero']}, {'layer': 'compile-vs-interp'},
                        {'node': {**node, 'k': [{'t': ['rec', []]}, {'t': ['set', ['int'], 1]}]}}):
            self.assertIsNone(fx_hetero.known_expression({**f, **changed}))

    def test_live_and_json_probe_kinds_match(self):
        import json
        n, _ = fx_hetero.heterogeneous(fx_generation.Gen(random.Random(1)), 0)
        self.assertEqual(fx_hetero.heterogeneous_function_kinds(n.to_json()),
                         fx_hetero.heterogeneous_function_kinds(json.loads(json.dumps(n.to_json()))))

    def test_function_domains_and_set_map_ranges_retain_the_operand_kinds(self):
        # These nodes have no mixed set literal: the former classifier lost
        # D-31 when functions were keys, or a set-map read a mixed range.
        g = fx_generation.Gen(random.Random(212270154))
        covered = set()
        for i in range(14 * 21):
            n, inputs = fx_hetero.heterogeneous(g, i)
            expected = {k.ty[0] for k in inputs['vF'].kids}
            if 'rec' in expected and expected <= {'rec', 'tup', 'fcn'}:
                kinds = fx_hetero.heterogeneous_function_kinds(n.to_json())
                self.assertTrue(expected <= set(kinds), n.render())
                self.assertTrue(fx_hetero.function_comparison_defect(kinds, 'Attempted to compare record:'), n.render())
                covered.add(n.tag.split(':')[1])
        self.assertEqual(covered, OPERATORS)

    def test_unrelated_mapped_values_do_not_make_a_domain_error_expected(self):
        kids = [{'t': ['int', 2]}, {'t': ['rec', []]}, {'t': ['str']}, {'t': ['tup', []]}]
        node = {'t': ['fcn', ['mixed'], ['mixed'], 2], 'k': kids,
                'p': ['(', 0, ' :> ', 1, ' @@ ', 2, ' :> ', 3, ')']}
        kinds = fx_hetero.heterogeneous_function_kinds(node)
        self.assertEqual(kinds, ['int', 'str'])
        self.assertFalse(fx_hetero.function_comparison_defect(kinds, 'Attempted to compare integer with non-integer'))

    def test_same_domain_function_value_errors_are_not_defects(self):
        node = {'t': ['set', ['mixed'], 2], 'p': ['{', 0, ', ', 1, '}'],
                'k': [{'t': ['rec', [['a', ['int', 1]]]]},
                      {'t': ['fcn', ['str'], ['bool'], 1]}]}
        kinds = fx_hetero.heterogeneous_function_kinds(node)
        self.assertFalse(fx_hetero.function_comparison_defect(kinds, 'Attempted to compare integer with non-integer TRUE'))
        self.assertFalse(fx_hetero.function_comparison_defect(['tup', 'fcn'], 'Attempted to compare integer with non-integer TRUE'))

    def test_equal_size_domain_key_type_errors_are_not_defects(self):
        for msg in ('Attempted to compare integer 0 with non-integer: "a"',
                    'Attempted to check equality of integer 1 with non-integer:\n"A"',
                    'Attempted to check equality of string "A" with non-string:\n1'):
            self.assertFalse(fx_hetero.function_comparison_defect(['rec', 'tup'], msg), msg)
            node = {'t': ['set', ['mixed'], 2], 'p': ['{', 0, ', ', 1, '}'],
                    'k': [{'t': ['rec', []]}, {'t': ['tup', []]}]}
            finding = {'layer': 'interp-vs-tlc', 'kind': 'error-vs-value', 'node': node,
                       'tlc': ['err', msg], 'tlx': ['ok', '{}']}
            self.assertIsNone(fx_hetero.known_expression(finding), msg)
            want = {'result': 'error', 'distinct': 1, 'generated': 1, 'depth': 1}
            got = {'result': 'success', 'distinct': 2, 'generated': 2, 'depth': 2}
            self.assertIsNone(fs_judgment.heterogeneous_issue(
                want, got, 'interp', 'difference', ['result'], msg, '', ['rec', 'tup']), msg)


if __name__ == '__main__':
    unittest.main()
