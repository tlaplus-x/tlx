"""Scheduling regression tests for the generated-certificate verifier."""

import contextlib
import importlib.util
import io
from pathlib import Path
import subprocess
import sys
import threading
import time
import unittest
from unittest.mock import patch

from tempdirs import TemporaryDirectory


spec = importlib.util.spec_from_file_location(
    "check_generated", Path(__file__).resolve().parents[2] / "proofs/check_generated.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


HISTORY_SOURCE = "\n".join([
    "fun i => s.2 i ∧ q i e",
    "m.step s.1 t.1 w s.2",
    "m.transfer s.1 t.1 w s.2",
    "namespace TlxOptimization.GeneratedHistory",
    "def after := (model sem).reduced",
    "end TlxOptimization.GeneratedHistory",
]) + "\n"

FIELD_SOURCE = "\n".join([
    "def mask (p : K → P) (v : K → F → V) : K → F → V :=",
    "  fun k f => if m.live (p k) f then v k f else m.missing f",
    "def observations (p : K → P) (v : K → F → V) : K → F → V :=",
    "  fun k f => if m.observed (p k) f then v k f else m.missing f",
    "def seed (c : C) (b : B) (w : W) : State C K P F V :=",
    "  s = m.project (m.seed c b w)",
    "def advance (s : State C K P F V) (d : C) (b : B) (w : W) : State C K P F V :=",
    "  t = m.project (m.advance s t.1 b w)",
    "    fun k f => if k = a ∧ m.writes b f = true then m.value b s.1 d w s.2.1 input f else s.2.2 k f",
    "namespace TlxOptimization.GeneratedField",
    "def model : FieldRule.Model C Key Phase Field V BranchId W where",
    "  readsActor := readsActor",
    "  writes := writes",
    "  readsGlobal := readsGlobal",
    "  observed := observed",
    "def after := (model sem).reduced",
    "end TlxOptimization.GeneratedField",
]) + "\n"


class LeanConcurrency(unittest.TestCase):
    def test_jobs_caps_positive_checks_mutations_and_field_probe_together(self):
        for jobs in (1, 2):
            with self.subTest(jobs=jobs), TemporaryDirectory() as tmp:
                paths = [Path(tmp) / name for name in ("Field.lean", "Fast.lean")]
                for path in paths:
                    path.write_text(FIELD_SOURCE if path.name == "Field.lean" else HISTORY_SOURCE)
                lock = threading.Lock()
                active = peak = positives = negatives = probes = 0

                def invoke(lean, path):
                    nonlocal active, peak, positives, negatives, probes
                    probe = path.name == "Probe.lean"
                    broken = path.name == "Broken.lean"
                    with lock:
                        active += 1
                        peak = max(peak, active)
                        if probe:
                            probes += 1
                        else:
                            positives += not broken
                            negatives += broken
                    try:
                        if probe:
                            time.sleep(0.4)
                            return subprocess.CompletedProcess([], 0, "true\n")
                        time.sleep(0.02)
                        if broken:
                            return subprocess.CompletedProcess([], 1, "error: unsolved goals")
                        text = path.read_text()
                        namespace = (
                            "GeneratedField" if "namespace TlxOptimization.GeneratedField" in text
                            else "GeneratedHistory")
                        output = "\n".join(
                            f"'TlxOptimization.{namespace}.{name}' does not depend on any axioms"
                            for name in checker.THEOREMS)
                        return subprocess.CompletedProcess([], 0, output)
                    finally:
                        with lock:
                            active -= 1

                argv = ["check_generated.py", *map(str, paths), "--negative", "--jobs", str(jobs)]
                with patch.object(sys, "argv", argv), \
                     patch.object(checker, "find_lean", return_value="fake-lean"), \
                     patch.object(checker.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "Lean test")), \
                     patch.object(checker, "invoke", side_effect=invoke), \
                     contextlib.redirect_stdout(io.StringIO()):
                    checker.main()
                self.assertEqual((positives, probes, negatives, active), (2, 1, 14, 0))
                self.assertLessEqual(peak, jobs)

    def test_sharding_partitions_all_positive_and_negative_checks(self):
        with TemporaryDirectory() as tmp:
            paths = [Path(tmp) / name for name in ("Field.lean", "Fast.lean")]
            for path in paths:
                path.write_text(FIELD_SOURCE if path.name == "Field.lean" else HISTORY_SOURCE)

            seen_pos = []
            seen_neg = []
            lock = threading.Lock()

            def invoke(lean, path):
                text = path.read_text()
                if path.name == "Probe.lean":
                    return subprocess.CompletedProcess([], 0, "true\n")
                if path.name == "Broken.lean":
                    with lock:
                        seen_neg.append(text)
                    return subprocess.CompletedProcess([], 1, "error: unsolved goals")
                with lock:
                    seen_pos.append(path.name)
                namespace = (
                    "GeneratedField" if "namespace TlxOptimization.GeneratedField" in text
                    else "GeneratedHistory")
                output = "\n".join(
                    f"'TlxOptimization.{namespace}.{name}' does not depend on any axioms"
                    for name in checker.THEOREMS)
                return subprocess.CompletedProcess([], 0, output)

            total = 3
            for idx in range(1, total + 1):
                argv = ["check_generated.py", *map(str, paths), "--negative", "--jobs", "2", "--shard", f"{idx}/{total}"]
                with patch.object(sys, "argv", argv), \
                     patch.object(checker, "find_lean", return_value="fake-lean"), \
                     patch.object(checker.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "Lean test")), \
                     patch.object(checker, "invoke", side_effect=invoke), \
                     contextlib.redirect_stdout(io.StringIO()):
                    checker.main()

            self.assertEqual(sorted(seen_pos), ["Fast.lean", "Field.lean"])
            self.assertEqual(len(seen_neg), 14)
            self.assertEqual(len(set(seen_neg)), 14)

    def test_parse_shard_rejects_invalid_specs(self):
        for bad in ("0/4", "5/4", "1/0", "abc", "1/2/3"):
            with self.subTest(bad=bad), self.assertRaises(checker.argparse.ArgumentTypeError):
                checker.parse_shard(bad)
        self.assertEqual(checker.parse_shard("2/4"), (2, 4))

    def test_preamble_directives_only_emits_depth_zero_unscoped_directives(self):
        preamble = "\n".join([
            "/-",
            "set_option fakeInsideBlockComment true",
            "namespace FakeInComment",
            "-/",
            "-- set_option fakeLineComment true",
            "set_option autoImplicit false",
            "set_option maxHeartbeats 0 in",
            "namespace TlxOptimization.ThresholdSymRule",
            "open TlxOptimization ThresholdCounterRule EquivRule",
            "set_option linter.unusedVariables false",
            "section Inner",
            "open Foo",
            "end Inner",
            "end TlxOptimization.ThresholdSymRule",
            "set_option autoImplicit false",
            "open TlxOptimization",
        ])
        self.assertEqual(
            checker.preamble_directives(preamble),
            "set_option autoImplicit false\nopen TlxOptimization\n",
        )

    def test_preamble_cache_reuses_olean_and_falls_back_when_missing(self):
        with TemporaryDirectory() as tmp:
            cache_dir = Path(tmp) / "cache"
            cache_dir.mkdir()
            calls = []

            def fake_run(cmd, **kwargs):
                calls.append(cmd)
                if "-o" in cmd:
                    olean_path = Path(cmd[cmd.index("-o") + 1])
                    olean_path.write_bytes(b"fake-olean")
                    return subprocess.CompletedProcess(cmd, 0, "")
                return subprocess.CompletedProcess(cmd, 1, "error: Tactic 'decide' failed")

            preamble = "set_option autoImplicit false\nnamespace Foo\nopen Bar\nend Foo\n"
            body = "namespace TlxOptimization.GeneratedKeyedChooseSymmetry\nend TlxOptimization.GeneratedKeyedChooseSymmetry\n"
            cache = checker.PreambleCache("fake-lean", cache_dir)
            with patch.object(checker.subprocess, "run", side_effect=fake_run):
                cache.precompile([preamble, preamble])
                self.assertEqual(len(calls), 1)
                bad = Path(tmp) / "Broken.lean"
                res = cache.invoke_with_preamble(bad, preamble, body)
                self.assertEqual(res.returncode, 1)
                written = bad.read_text()
                self.assertTrue(written.startswith("import Preamble_"))
                self.assertIn("set_option autoImplicit false\n", written)
                self.assertNotIn("open Bar", written)
                self.assertIn(body, written)
                cache.precompile(["def single := 1\n"])
                self.assertEqual(len(calls), 2)
                with patch.object(checker, "invoke", return_value=subprocess.CompletedProcess([], 1, "error: unsolved goals")) as mock_inv:
                    fallback = cache.invoke_with_preamble(bad, "def single := 1\n", body)
                    self.assertEqual(fallback.returncode, 1)
                    mock_inv.assert_called_once()
                    self.assertEqual(bad.read_text(), "def single := 1\n" + body)

    def test_split_cacheable_prefix_strips_generated_metadata_and_shares_kernel(self):
        orig_a = "\n".join([
            "set_option autoImplicit false",
            "namespace TlxOptimization",
            "def base := 1",
            "end TlxOptimization",
            "namespace TlxOptimization.Generated",
            'def rule : String := "spec-a"',
            "end TlxOptimization.Generated",
            "namespace TlxOptimization.EquivRule",
            "def eq := 1",
            "end TlxOptimization.EquivRule",
            "namespace TlxOptimization.TailRule",
            "def ok := true",
            "end TlxOptimization.TailRule",
        ]) + "\n"
        orig_b = orig_a.replace('"spec-a"', '"spec-b"')
        mut_a = orig_a.replace("def ok := true", "def ok := false")
        mut_b = orig_b.replace("def ok := true", "def ok := false")
        pre_a, body_a = checker.split_cacheable_prefix(orig_a, mut_a, min_bytes=10)
        pre_b, body_b = checker.split_cacheable_prefix(orig_b, mut_b, min_bytes=10)
        self.assertIsNotNone(pre_a)
        self.assertEqual(pre_a, pre_b)
        self.assertNotIn("TlxOptimization.Generated", pre_a)
        self.assertIn("TlxOptimization.Generated", body_a)
        self.assertIn("def ok := false", body_a)
        self.assertNotEqual(body_a, body_b)
        early_mut = orig_a.replace("def base := 1", "def base := 2")
        self.assertEqual(checker.split_cacheable_prefix(orig_a, early_mut, min_bytes=10), (None, early_mut))

    def test_noncomputable_section_and_mutual_do_not_split_mid_namespace(self):
        orig = "\n".join([
            "set_option autoImplicit false",
            "namespace TlxOptimization.EquivRule",
            "noncomputable section",
            "mutual",
            "  def f : Nat -> Nat | 0 => 0 | n + 1 => g n",
            "  def g : Nat -> Nat | 0 => 1 | n + 1 => f n",
            "end",
            "open InnerShouldNotLeak",
            "def mid := 1",
            "end",
            "open StillInsideNamespace",
            "def tail := 2",
            "end TlxOptimization.EquivRule",
            "namespace TlxOptimization.After",
            "def after := 3",
            "end TlxOptimization.After",
        ]) + "\n"
        mut_mid = orig.replace("def mid := 1", "def mid := 9")
        mut_tail = orig.replace("def tail := 2", "def tail := 9")
        self.assertEqual(checker.split_cacheable_prefix(orig, mut_mid, min_bytes=10), (None, mut_mid))
        self.assertEqual(checker.split_cacheable_prefix(orig, mut_tail, min_bytes=10), (None, mut_tail))
        mut_after = orig.replace("def after := 3", "def after := 9")
        pre, body = checker.split_cacheable_prefix(orig, mut_after, min_bytes=10)
        self.assertIsNotNone(pre)
        self.assertTrue(pre.endswith("end TlxOptimization.EquivRule\n"))
        self.assertTrue(body.startswith("namespace TlxOptimization.After\n"))
        self.assertEqual(checker.preamble_directives(pre), "set_option autoImplicit false\n")
        unbalanced = "end Stray\n" + orig
        self.assertEqual(checker.split_cacheable_prefix(unbalanced, unbalanced.replace("def after := 3", "def after := 9"), min_bytes=10), (None, unbalanced.replace("def after := 3", "def after := 9")))

    def test_check_mutation_rejects_malformed_scope_errors_even_with_cascading_tactic_errors(self):
        for bad_diag in (
            "error(lean.unknownIdentifier): Unknown identifier 'HasNatAtom'\nerror: unsolved goals\n",
            "error: Invalid 'end': There is no current scope to end\nerror: Tactic 'constructor' failed\n",
            "error: Invalid `end`: There is no current scope to end\nerror: Tactic 'decide' failed\n",
            "error: unexpected token 'end'\nerror: unsolved goals\n",
        ):
            with self.subTest(diag=bad_diag):
                with patch.object(checker, "invoke", return_value=subprocess.CompletedProcess([], 1, bad_diag)):
                    with self.assertRaises(RuntimeError) as ctx:
                        checker.check_mutation("fake-lean", Path("Cert.lean"), ("def x := 1\n", "test-mut", None))
                    self.assertIn("malformed Lean error", str(ctx.exception))

    def test_partition_sharded_tasks_balances_heavy_positives_and_colocates_prefixes(self):
        spec_sizes = [1_300_000, 1_200_000, 1_100_000, 1_000_000]
        pre_a = "A" * 50_000
        pre_b = "B" * 50_000
        tasks = [
            ("pos", 0, None),
            ("pos", 1, None),
            ("pos", 2, None),
            ("pos", 3, None),
            ("neg", 0, ("body_a1", "a1", pre_a)),
            ("neg", 0, ("body_a2", "a2", pre_a)),
            ("neg", 1, ("body_a3", "a3", pre_a)),
            ("neg", 2, ("body_b1", "b1", pre_b)),
            ("neg", 3, ("body_b2", "b2", pre_b)),
            ("neg", 0, ("S" * 60_000, "s1", None)),
            ("neg", 1, ("S" * 60_000, "s2", None)),
            ("neg", 2, ("S" * 60_000, "s3", None)),
            ("neg", 3, ("S" * 60_000, "s4", None)),
        ]
        buckets = checker.partition_sharded_tasks(spec_sizes, tasks, 4)
        self.assertEqual(len(buckets), 4)
        flat = [t for b in buckets for t in b]
        self.assertEqual(len(flat), len(tasks))
        self.assertEqual(set((t[0], t[1], t[2][1] if t[2] else None) for t in flat),
                         set((t[0], t[1], t[2][1] if t[2] else None) for t in tasks))
        self.assertEqual([sum(1 for t in b if t[0] == "pos") for b in buckets], [1, 1, 1, 1])
        pre_a_shards = {i for i, b in enumerate(buckets) for t in b if t[0] == "neg" and t[2][2] == pre_a}
        pre_b_shards = {i for i, b in enumerate(buckets) for t in b if t[0] == "neg" and t[2][2] == pre_b}
        self.assertEqual(len(pre_a_shards), 1)
        self.assertEqual(len(pre_b_shards), 1)
        self.assertEqual(buckets, checker.partition_sharded_tasks(spec_sizes, tasks, 4))

    def test_extract_mutated_kernel_prefix_and_rejection_cache(self):
        orig_a = "\n".join([
            "set_option autoImplicit false",
            "namespace TlxOptimization.Generated",
            'def rule : String := "spec-a"',
            "end TlxOptimization.Generated",
            "namespace TlxOptimization.Kernel",
            "def f := 1",
            "end TlxOptimization.Kernel",
            "namespace TlxOptimization.Tail",
            "def g := 2",
            "end TlxOptimization.Tail",
        ]) + "\n"
        orig_b = orig_a.replace('"spec-a"', '"spec-b"')
        mut_a = orig_a.replace("def f := 1", "def f := 9")
        mut_b = orig_b.replace("def f := 1", "def f := 9")
        kp_a = checker.extract_mutated_kernel_prefix(orig_a, mut_a, min_bytes=10)
        kp_b = checker.extract_mutated_kernel_prefix(orig_b, mut_b, min_bytes=10)
        self.assertIsNotNone(kp_a)
        self.assertEqual(kp_a, kp_b)
        self.assertNotIn("TlxOptimization.Generated", kp_a)
        self.assertNotIn("TlxOptimization.Tail", kp_a)
        self.assertIn("def f := 9", kp_a)
        # Mutation in the final top-level block is not truncated.
        mut_tail = orig_a.replace("def g := 2", "def g := 8")
        self.assertIsNone(checker.extract_mutated_kernel_prefix(orig_a, mut_tail, min_bytes=10))

        with TemporaryDirectory() as tmp:
            cache = checker.PreambleCache("fake-lean", Path(tmp) / "cache")
            bad = Path(tmp) / "Broken.lean"
            calls = []

            def fake_invoke(_lean, p):
                text = p.read_text()
                calls.append(text)
                if "def f := 9" in text:
                    return subprocess.CompletedProcess([], 1, "error: unsolved goals")
                if "TlxOptimization.Tail" in text:
                    return subprocess.CompletedProcess([], 1, "error: type mismatch")
                return subprocess.CompletedProcess([], 0, "")

            with patch.object(checker, "invoke", side_effect=fake_invoke):
                # Identical rejected kernel prefix runs Lean once across two certificates.
                r1 = cache.invoke_kernel_rejection(bad, kp_a, mut_a)
                r2 = cache.invoke_kernel_rejection(bad, kp_b, mut_b)
                self.assertEqual((r1.returncode, r2.returncode), (1, 1))
                self.assertEqual(len(calls), 1)
                # When prefix alone succeeds, falls back to full mutated certificate.
                kp_ok = kp_a.replace("def f := 9", "def f := 1")
                r3 = cache.invoke_kernel_rejection(bad, kp_ok, orig_a)
                self.assertEqual(r3.returncode, 1)
                self.assertIn("error: type mismatch", r3.stdout)
                self.assertEqual(len(calls), 3)

        # Sharding co-locates identical kernel_prefix mutations on one shard.
        kpre = "K" * 20_000
        ktasks = [
            ("pos", 0, None),
            ("pos", 1, None),
            ("neg", 0, ("full_0", "k1", None, kpre)),
            ("neg", 1, ("full_1", "k1", None, kpre)),
        ]
        kbuckets = checker.partition_sharded_tasks([50_000, 50_000], ktasks, 2)
        k_shards = {i for i, b in enumerate(kbuckets) for t in b if t[0] == "neg" and t[2][3] == kpre}
        self.assertEqual(len(k_shards), 1)

    def test_stubborn_por_negative_mutations_distinguish_inapplicable_from_missing(self):
        preamble = "\n".join([
            "!(writesPhase a i && writesPhase b i))",
            "(sa.isUnion && sb.isUnion && !readsSet a l && !readsSet b l))",
            "| .union (some ts) => ts.contains t",
            "| .gt | .ge => decide (0 < hi)",
            "finAll PCount (fun i => !(wPhase i && oPhase i))",
        ]) + "\n"

        def make_cert(act_count, nes_line, indep_line, int_line, inv_hex):
            return "\n".join([
                preamble,
                "namespace TlxOptimization.GeneratedStubbornPor",
                f"abbrev ActCount : Nat := {act_count}",
                indep_line,
                int_line,
                nes_line,
                f"def invisibleMask : Nat := {inv_hex}",
                "def after := (model sem).concrete",
                "end TlxOptimization.GeneratedStubbornPor",
            ]) + "\n"

        with TemporaryDirectory() as tmp:
            # 1. Witnessed plan (non-zero nesMask + dependent pair): both targeted mutations scheduled.
            p_wit = Path(tmp) / "Witness.lean"
            p_wit.write_text(make_cert(
                3,
                "def nesMask (a : Fin ActCount) (gi : Nat) : Nat :=\n  (if a.val < 1 then 0x2 else 0)",
                "def independentMask (a : Fin ActCount) : Nat :=\n  (if a.val < 1 then 0x2 else (if a.val < 2 then 0x1 else 0))",
                "def interferenceMask (a : Fin ActCount) : Nat :=\n  (if a.val < 1 then 0x5 else (if a.val < 2 then 0x6 else 0x7))",
                "0x1",
            ))
            _, _, _, muts = checker.plan_certificate("fake-lean", p_wit, negative=True, run_positive=False)
            labels = {m[1] for m in muts}
            self.assertIn("dropped true enabler from nesMask", labels)
            self.assertIn("marked conflicting writers independent", labels)
            self.assertIn("marked visible action invisible", labels)
            self.assertIn("dropped dependent action from interferenceMask", labels)

            # 2. Upper-bound monotonic counter plan (Channels shape: all-zero nesMask, some dependent pair):
            #    NES deletion is inapplicable and skipped, while remaining mutations run.
            p_chan = Path(tmp) / "Channels.lean"
            p_chan.write_text(make_cert(
                4,
                "def nesMask (_a : Fin ActCount) (_gi : Nat) : Nat :=\n  0",
                "def independentMask (a : Fin ActCount) : Nat :=\n  (if a.val < 2 then 0xc else 0x3)",
                "def interferenceMask (a : Fin ActCount) : Nat :=\n  (if a.val < 2 then 0x3 else 0xc)",
                "0x3",
            ))
            _, _, _, muts_chan = checker.plan_certificate("fake-lean", p_chan, negative=True, run_positive=False)
            labels_chan = {m[1] for m in muts_chan}
            self.assertNotIn("dropped true enabler from nesMask", labels_chan)
            self.assertIn("marked conflicting writers independent", labels_chan)
            self.assertIn("marked visible action invisible", labels_chan)
            self.assertIn("dropped dependent action from interferenceMask", labels_chan)

            # 3. Fully independent distinct pairs (Flags / Toggle shape): switches to self-independence
            #    corruption (`indepIrrefl`) instead of a no-op distinct-pair mutation.
            p_flags = Path(tmp) / "Flags.lean"
            p_flags.write_text(make_cert(
                2,
                "def nesMask (_a : Fin ActCount) (_gi : Nat) : Nat :=\n  0",
                "def independentMask (a : Fin ActCount) : Nat :=\n  (if a.val < 1 then 0x2 else 0x1)",
                "def interferenceMask (a : Fin ActCount) : Nat :=\n  (if a.val < 1 then 0x1 else 0x2)",
                "0",
            ))
            _, _, _, muts_flags = checker.plan_certificate("fake-lean", p_flags, negative=True, run_positive=False)
            labels_flags = {m[1] for m in muts_flags}
            self.assertNotIn("dropped true enabler from nesMask", labels_flags)
            self.assertNotIn("marked conflicting writers independent", labels_flags)
            self.assertIn("marked self-action independent", labels_flags)
            self.assertIn("marked visible action invisible", labels_flags)
            self.assertIn("dropped dependent action from interferenceMask", labels_flags)

            # 4. Missing required declaration still fails loudly.
            p_missing = Path(tmp) / "Missing.lean"
            p_missing.write_text(p_wit.read_text().replace("def nesMask", "def renamedNesMask"))
            with self.assertRaises(RuntimeError):
                checker.plan_certificate("fake-lean", p_missing, negative=True, run_positive=False)

    def test_erased_equiv_key_atom_fallback_targets_retained_live_origin_key(self):
        preamble = "\n".join(dict.fromkeys(rule[0] for rule in checker.MUTATION_RULES["GeneratedErasedEquivSymmetry"])) + "\n"
        gen_body = "\n".join([
            "namespace TlxOptimization.GeneratedErasedEquivSymmetry",
            "abbrev PartialCount : Nat := 1",
            "def partialSchema (r : Fin PartialCount) : RecordSchema :=",
            '  match r.val with',
            '  | 0 => RecordSchema.record [("cfg", RecordSchema.record [("seen", RecordSchema.leaf true)]), ("note", RecordSchema.leaf false)]',
            '  | _ => RecordSchema.leaf true',
            "def liveOrigin (i : Fin LiveLeafCount) : Fin PartialCount × FieldPath :=",
            '  match i.val with',
            '  | 0 => (⟨0, by decide⟩, ["cfg", "seen"])',
            '  | _ => (⟨0, by decide⟩, [])',
            "def deadSlot (r : Fin PartialCount) (p : FieldPath) : Option (Fin HiddenCount) :=",
            '  match r.val, p with',
            '  | 0, ["note"] => some ⟨0, by decide⟩',
            '  | _, _ => none',
            "def partialVar (r : Fin PartialCount) : VarId := ⟨2, by decide⟩",
            "def keyAtom (k : String) : Nat :=",
            "  match k with",
            '  | "idle" => 0',
            '  | "cfg" => 1',
            '  | "seen" => 2',
            '  | "busy" => 3',
            "  | _ => 4",
            "def validatedInitShadowed : List ShadowedObl := []",
            "def validatedStepShadowed : List ShadowedObl := [⟨0, 5, 6⟩]",
            "def initBranchObls (b : Fin initBranches.length) : List ShadowedObl :=\n  match b.val with\n  | 0 => []\n  | _ => []",
            "def stepBranchObls (b : Fin stepBranches.length) : List ShadowedObl :=\n  match b.val with\n  | 0 => [⟨0, 5, 6⟩]\n  | _ => []",
            "def after := (model sem).reduced",
            "end TlxOptimization.GeneratedErasedEquivSymmetry",
        ]) + "\n"
        with TemporaryDirectory() as tmp:
            cert_path = Path(tmp) / "NoSharedParent.lean"
            cert_path.write_text(preamble + gen_body)
            _, _, _, muts = checker.plan_certificate("fake-lean", cert_path, negative=True, run_positive=False)
            ka_muts = [m for m in muts if m[1] == "corrupted keyAtom binding against EquivRule branches"]
            self.assertEqual(len(ka_muts), 1)
            mutated = (ka_muts[0][2] or "") + ka_muts[0][0]
            self.assertIn('  | "idle" => 0', mutated)
            self.assertIn('  | "cfg" => 10000', mutated)
            self.assertNotIn('  | "cfg" => 1\n', mutated)

            # Shadowed-obligation mutations must delete an expected entry and substitute a
            # foreign-guard term without touching any `some` wrapper.
            del_muts = [m for m in muts if m[1] == "deleted expected shadowed step obligation entry"]
            self.assertEqual(len(del_muts), 1)
            del_src = (del_muts[0][2] or "") + del_muts[0][0]
            self.assertIn("def validatedStepShadowed : List ShadowedObl := [⟨0, 5, 6⟩]", del_src)
            self.assertIn("  | 0 => []\n  | _ => []\ndef after", del_src)
            sub_muts = [m for m in muts if m[1] == "substituted shadowed step obligation from another guard"]
            self.assertEqual(len(sub_muts), 1)
            sub_src = (sub_muts[0][2] or "") + sub_muts[0][0]
            self.assertIn("def validatedStepShadowed : List ShadowedObl := [⟨0, 6, 7⟩]", sub_src)
            self.assertIn("  | 0 => [⟨0, 6, 7⟩]", sub_src)

            # Missing retained liveOrigin keys in keyAtom must fail loudly rather than mutating `"idle"`.
            bad_path = Path(tmp) / "MissingKeyAtom.lean"
            bad_path.write_text((preamble + gen_body).replace('  | "cfg" => 1\n', "").replace('  | "seen" => 2\n', ""))
            with self.assertRaises(RuntimeError):
                checker.plan_certificate("fake-lean", bad_path, negative=True, run_positive=False)


if __name__ == "__main__":
    unittest.main()
