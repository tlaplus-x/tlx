"""doccheck exit status and fixture handling, run against throwaway repository roots."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import doccheck
import reduction_inventory

SCRIPT = Path(__file__).resolve().parent.parent / "doccheck.py"
KNOWN = "TLX_" + "KNOWN"
MISSING = "TLX_" + "NO_SUCH_KNOB"
BOGUS = "TLX_" + "BOGUS"
NEW_TOPIC = "docs/" + "new-topic.md"


def standards():
    ids = [f"{area}-{n:02}" for area, count in
           [("CODE", 24), ("DOC", 12), ("HARNESS", 22), ("ARCH", 10)]
           for n in range(1, count + 1)]
    index = "\n".join(f"| [{i}](#{i.lower()}) | Criterion | {i.split('-')[0]} |" for i in ids)
    rules = "\n".join(f"### {i}\n" + "\n".join(
        f"- **{field}:** Evidence." for field in ["Rule", "Rationale", "Checked by", "Example"])
        for i in ids)
    return f"# Standards\n## Rule index\n{index}\n## Rules\n{rules}\n"


def design_doc(names):
    rows = "\n".join(f"| {Path(name).stem} | [{Path(name).name}]({Path(name).name}) |"
                      for name in names)
    return ("# design\n\nWhere each topic is documented (every topic has one home):\n\n"
            "| Topic | Document |\n|---|---|\n" + rows + "\n")


def fixture_files(files):
    base = {"crates/tlx-base/src/knobs.rs": f'flag("{KNOWN}")\n',
            "README.md": "# tlx\n", "AGENTS.md": "# agents\n",
            "docs/development-standards.md": standards(), **files}  # doccheck: ignore
    if "docs/design.md" not in files:
        docs = sorted(name for name in base
                      if name.startswith("docs/") and name.count("/") == 1
                      and name.endswith(".md") and name != "docs/design.md")
        base["docs/design.md"] = design_doc(docs)
    return base


def run_doccheck(files, *args, tracked=None, drop=()):
    with tempfile.TemporaryDirectory(prefix="tlx-doccheck-test-") as tmp:
        root = Path(tmp)
        files = fixture_files(files)
        files = {name: text for name, text in files.items() if name not in drop}
        for name, text in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
            if name == "target/test-release/tlx":
                path.chmod(0o755)
        if tracked is not None:
            subprocess.run(["git", "init", "-q", str(root)], check=True, capture_output=True)
            subprocess.run(["git", "-C", str(root), "add", "--", *tracked], check=True, capture_output=True)
        result = subprocess.run([sys.executable, str(SCRIPT), str(root), *args],
                                text=True, capture_output=True)
        calls = root / 'target/test-release/calls.jsonl'
        result.parse_calls = [json.loads(line) for line in calls.read_text().splitlines()] if calls.exists() else []
        return result


def reduction_missing(result):
    """(configuration-missing, optimizing-docs-missing) rule label sets."""
    config, docs = set(), set()
    config_prefix = "docs/configuration.md: missing reduction rule "
    optimization_prefix = "docs/optimization.md: missing reduction rule "
    for line in result.stdout.splitlines():
        if line.startswith(config_prefix):
            config.add(line[len(config_prefix):])
        elif line.startswith(optimization_prefix):
            docs.add(line[len(optimization_prefix):].split(" (not in ", 1)[0])
    return config, docs


def reduction_rule_count(result):
    match = re.search(r"^reduction inventory: .*\brules=(\d+)\s*$", result.stdout, re.M)
    return int(match.group(1)) if match else None


class DoccheckTest(unittest.TestCase):
    def test_clean_tree_exits_zero(self):
        result = run_doccheck({})
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("-- 0 problems", result.stdout)

    def test_problem_exits_one_and_keeps_output_format(self):
        result = run_doccheck({"README.md": "see [x](missing.md)\n"})
        self.assertEqual(result.returncode, 1)
        self.assertIn("README.md:1: broken link missing.md", result.stdout)
        self.assertIn("-- 1 problems", result.stdout)

    def test_fixture_path_in_code_is_reported_unless_marked(self):
        line = 'write("docs/' + 'fixture.md")'
        self.assertEqual(run_doccheck({"scripts/t.py": line + "\n"}).returncode, 1)
        marked = line + "  # doccheck: " + "ignore\n"
        result = run_doccheck({"scripts/t.py": marked})
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_public_entrypoints_reject_broken_links_and_accept_repair(self):
        for path in ["CONTRIBUTING.md", "SECURITY.md", ".agents/skills/check/SKILL.md", "bench/guide.md"]:
            with self.subTest(path=path):
                bad = run_doccheck({path: "[broken](missing.md)\n"})
                self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
                self.assertIn(f"{path}:1: broken link", bad.stdout)
                good = run_doccheck({path: "[fixed](#here)\n## Here\n"})
                self.assertEqual(good.returncode, 0, good.stdout + good.stderr)

    def test_a_partial_checkout_names_what_it_cannot_check(self):
        result = run_doccheck({}, drop=("AGENTS.md",))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("documents: absent from this checkout, not checked: AGENTS.md", result.stdout)
        self.assertIn("-- 0 problems", result.stdout)

    def test_a_link_to_a_file_the_checkout_lacks_is_still_broken(self):
        for link, target in [("missing.md", "missing.md"),
                             ("../AGENTS.md", "../AGENTS.md"),
                             ("../bench/records/one.json", "../bench/records/one.json")]:
            with self.subTest(link=link):
                result = run_doccheck({"docs/performance.md": f"[x]({link})\n"}, drop=("AGENTS.md",))
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"docs/performance.md:1: broken link {target}", result.stdout)

    def test_only_tracked_skill_and_bench_markdown_is_selected(self):
        files = {".agents/skills/tracked/SKILL.md": "# Checked\n",
                 ".agents/skills/local/SKILL.md": "[local](missing.md)\n",
                 "bench/local.md": "[local](missing.md)\n"}
        result = run_doccheck(files, tracked=[".agents/skills/tracked/SKILL.md"])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        files[".agents/skills/tracked/SKILL.md"] = "[bad](missing.md)\n"
        self.assertEqual(run_doccheck(files, tracked=[".agents/skills/tracked/SKILL.md"]).returncode, 1)

    def test_duplicate_heading_slugs_and_explicit_anchors(self):
        text = ('# Same\n# Same\n# Same\n<a id="custom"></a>\n'
                '[a](#same) [b](#same-1) [c](#same-2) [d](#custom)\n')
        self.assertEqual(run_doccheck({"README.md": text}).returncode, 0)
        bad = run_doccheck({"README.md": text + "[bad](#same-3)\n"})
        self.assertEqual(bad.returncode, 1)
        self.assertIn("missing anchor #same-3", bad.stdout)

    def test_fences_ignore_pseudo_links_sections_and_headings(self):
        for fence in ["```", "~~~~", "   ````"]:
            with self.subTest(fence=fence):
                text = (f"{fence}markdown\n# Ghost\n[bad](missing.md)\n"
                        "docs/absent.md §99\n```\n" + fence + "\n# Real\n[ok](#real)\n")  # doccheck: ignore
                if fence == "```":
                    text = text.replace("```\n```\n", "```\n")
                good = run_doccheck({"README.md": text})
                self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
                bad = run_doccheck({"README.md": text + "[bad](#ghost)\n"})
                self.assertEqual(bad.returncode, 1)
                self.assertIn("missing anchor #ghost", bad.stdout)

    def test_standard_schema_rejects_damage_and_accepts_control(self):
        source = standards()
        mutations = {
            "duplicate ID": source.replace("### CODE-02", "### CODE-01"),
            "missing ID": source.replace("### CODE-01", "### Other"),
            "missing field": source.replace("- **Example:** Evidence.\n", "", 1),
            "empty field": source.replace("- **Rule:** Evidence.", "- **Rule:**", 1),
            "duplicate field": source.replace("- **Rule:** Evidence.", "- **Rule:** Evidence.\n- **Rule:** Again.", 1),
            "missing index": source.replace("| [CODE-01](#code-01) | Criterion | CODE |\n", ""),
            "duplicate index": source.replace("[CODE-02](#code-02)", "[CODE-01](#code-01)"),
            "wrong area": source.replace("| Criterion | CODE |", "| Criterion | DOC |", 1),
        }
        for damage, text in mutations.items():
            with self.subTest(damage=damage):
                result = run_doccheck({"docs/development-standards.md": text})  # doccheck: ignore
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("standards schema:", result.stdout)
        good = run_doccheck({})
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        self.assertIn("68 rules checked", good.stdout)

    def test_required_examples_refuse_missing_and_stale_binary(self):
        files = {"README.md": "```tla\n---- MODULE Good ----\n====\n```\n"}
        optional = run_doccheck(files)
        self.assertEqual(optional.returncode, 0, optional.stdout + optional.stderr)
        self.assertIn("parsing skipped (1 blocks)", optional.stdout)
        required = run_doccheck(files, "--require-examples")
        self.assertEqual(required.returncode, 1, required.stdout + required.stderr)
        self.assertIn("required example parsing unavailable", required.stdout)
        files["target/test-release/tlx"] = f"#!{sys.executable}\nraise SystemExit(2)\n"
        stale = run_doccheck(files, "--require-examples")
        self.assertEqual(stale.returncode, 1, stale.stdout + stale.stderr)
        self.assertIn("cannot parse a trivial module", stale.stdout)

    def test_required_examples_refuse_missing_prerequisite_even_without_modules(self):
        result = run_doccheck({}, "--require-examples")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("required example parsing unavailable", result.stdout)
        stale = run_doccheck({"target/test-release/tlx": f"#!{sys.executable}\nraise SystemExit(2)\n"},
                             "--require-examples")
        self.assertEqual(stale.returncode, 1, stale.stdout + stale.stderr)
        self.assertIn("required example parsing unavailable", stale.stdout)

    def test_required_examples_run_parse_only_and_propagate_errors(self):
        files = {"README.md": "```tla\n---- MODULE Good ----\n====\n```\n",
                 "target/test-release/tlx": f"#!{sys.executable}\n" +
                 "import sys, json\nfrom pathlib import Path\n" +
                 "with Path(__file__).with_name('calls.jsonl').open('a') as f:\n" +
                 "    f.write(json.dumps(sys.argv) + '\\n')\n" +
                 "assert sys.argv[1] == 'parse', sys.argv\n" +
                 "assert len(sys.argv) == 3, sys.argv\n" +
                 "raise SystemExit('BROKEN' in Path(sys.argv[2]).read_text())\n"}
        good = run_doccheck(files, "--require-examples")
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        self.assertIn("parse-only", good.stdout)
        self.assertIn("selected=1 executed=1 passed=1 failed=0 skipped=0", good.stdout)
        self.assertEqual(len(good.parse_calls), 2)
        for command in good.parse_calls:
            self.assertTrue(command[0].endswith('/target/test-release/tlx'), command)
            self.assertEqual(command[1], 'parse')
            self.assertEqual(len(command), 3)
        self.assertEqual([Path(c[2]).name for c in good.parse_calls], ['Probe.tla', 'Good.tla'])
        files["README.md"] = files["README.md"].replace("====", "BROKEN\n====")
        bad = run_doccheck(files, "--require-examples")
        self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
        self.assertIn("invalid TLA+ module", bad.stdout)
        self.assertIn("selected=1 executed=1 passed=0 failed=1 skipped=0", bad.stdout)

    def test_topic_map_fails_until_new_doc_is_registered(self):
        files = {NEW_TOPIC: "# New topic\n",
                 "docs/design.md": design_doc(["docs/development-standards.md"])}
        bad = run_doccheck(files)
        self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
        self.assertIn(f"docs/design.md: topic-ownership table does not list {NEW_TOPIC}",
                      bad.stdout)
        files["docs/design.md"] = design_doc(["docs/development-standards.md", NEW_TOPIC])
        good = run_doccheck(files)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)

    def test_dynamic_doc_stems_check_section_references(self):
        files = {"docs/reductions.md": "# Reductions\n\n## 1 First\n",
                 "README.md": "see reductions \u00a71\n"}
        good = run_doccheck(files)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        files["README.md"] = "see reductions \u00a799\n"
        bad = run_doccheck(files)
        self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
        self.assertIn("reductions.md has no \u00a799", bad.stdout)

    def test_missing_script_and_crate_paths_are_refused(self):
        # HARNESS-11: deleted scripts and crate modules must fail, naming the missing path.
        for path in ("scripts/nonexistent.py", "crates/tlx-layout/src/nonexistent.rs"):
            with self.subTest(path=path):
                bad = run_doccheck({"README.md": f"see `{path}`\n"})
                self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
                self.assertIn(f"README.md:1: missing file {path}", bad.stdout)
                parent = os.path.dirname(path)
                files = {"README.md": f"see `{path}`\n", path: "present\n"}
                good = run_doccheck(files)
                self.assertEqual(good.returncode, 0, good.stdout + good.stderr)

    def test_unknown_knob_literal_in_registry_is_not_accepted(self):
        files = {"crates/tlx-base/src/knobs.rs":
                 f'flag("{KNOWN}")\nconst NEG: &str = "{MISSING}";\n',
                 "README.md": f"use {KNOWN}\n"}
        good = run_doccheck(files)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        files["README.md"] = f"use {MISSING}\n"
        bad = run_doccheck(files)
        self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
        self.assertIn(f"README.md:1: unknown variable {MISSING}", bad.stdout)

    def test_proofs_markdown_is_fully_checked_and_repaired(self):
        cases = [
            ("[broken](missing.md)\n", "proofs/example/README.md:1: broken link missing.md", "# Example\n"),
            (f"uses {BOGUS}\n", f"proofs/example/README.md:1: unknown variable {BOGUS}", f"uses {KNOWN}\n"),
        ]
        for bad_text, expected, good_text in cases:
            with self.subTest(expected=expected):
                files = {"proofs/example/README.md": bad_text}
                bad = run_doccheck(files)
                self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
                self.assertIn(expected, bad.stdout)
                files["proofs/example/README.md"] = good_text
                good = run_doccheck(files)
                self.assertEqual(good.returncode, 0, good.stdout + good.stderr)

    def test_proof_family_requires_readme_and_repairs(self):
        cases = [
            ("proofs/new_family/Spec.tla", "---- MODULE Spec ----\n====\n"),
            ("proofs/new_lean/Check.lean", "theorem t : True := trivial\n"),
        ]
        for fixture, text in cases:
            family = fixture.split("/")[1]
            with self.subTest(family=family):
                files = {fixture: text}
                bad = run_doccheck(files)
                self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
                self.assertIn(f"proofs/{family}: missing README.md", bad.stdout)
                files[f"proofs/{family}/README.md"] = f"# {family}\n"
                good = run_doccheck(files)
                self.assertEqual(good.returncode, 0, good.stdout + good.stderr)

    def test_certificate_inventory_refuses_missing_and_repairs(self):
        cert = "crates/tlx-sema/src/optimize/NewRuleCertificate.lean"
        files = {
            cert: "theorem t : True := trivial\n",
            "docs/optimization.md": "# Optimization\n\nExisting coverage.\n",
        }
        bad = run_doccheck(files)
        self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
        self.assertIn(f"docs/optimization.md: missing coverage entry for {cert}", bad.stdout)
        files["docs/optimization.md"] += "NewRuleCertificate coverage.\n"
        good = run_doccheck(files)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        files["docs/optimization.md"] = "# Optimization\nNewRuleCertificate doccheck: ignore\n"
        ignored = run_doccheck(files)
        self.assertEqual(ignored.returncode, 1, ignored.stdout + ignored.stderr)
        self.assertIn(f"docs/optimization.md: missing coverage entry for {cert}", ignored.stdout)

    def test_reduction_rule_inventory_refuses_missing_and_repairs(self):
        code = (
            "fn install() {\n"
            "    let _ = AppliedReductionStage::new(\"new-rule-projection\", Vec::new(), None, cert);\n"
            "    let _ = self.install_automatic_projection(\"auto-rule-projection\", proj, false);\n"
            "}\n"
            "fn candidates() {\n"
            "    let candidates = std::iter::once_with(|| {\n"
            "        (\"table-rule-projection\", opt::unobserved_projection())\n"
            "    });\n"
            "}\n"
        )
        files = {
            "crates/tlx-eval/src/model/optimization.rs": code,
            "docs/configuration.md": "# Configuration\n",
            "docs/optimization.md": "# Optimization\n",
            "docs/reductions.md": "# Reductions\n",
        }
        bad = run_doccheck(files)
        self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
        self.assertIn("docs/configuration.md: missing reduction rule new-rule-projection", bad.stdout)
        self.assertIn("docs/configuration.md: missing reduction rule auto-rule-projection", bad.stdout)
        self.assertIn("docs/configuration.md: missing reduction rule table-rule-projection", bad.stdout)
        self.assertIn("missing reduction rule new-rule-projection (not in docs/optimization.md or docs/reductions.md)",
                      bad.stdout)
        files["docs/configuration.md"] = (
            "# Configuration\n\n`new-rule-projection`, `auto-rule-projection`, and `table-rule-projection`.\n"
        )
        files["docs/optimization.md"] = "# Optimization\n\n`new-rule-projection` and `auto-rule-projection`.\n"
        files["docs/reductions.md"] = "# Reductions\n\n`table-rule-projection`.\n"
        good = run_doccheck(files)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)

    def test_reduction_inventory_ignores_comments_and_cfg_test_blocks(self):
        files = {
            "crates/tlx-eval/src/model/optimization.rs": (
                "// AppliedReductionStage::new(\"comment-rule-projection\", x)\n"
                "/* (\"comment-table-projection\", opt::x()) */\n"
                "#[allow(dead_code)]\n"
                "#[cfg(test)]\n"
                "#[some(flag; {nested})]\n"
                "mod tests {\n"
                "    fn helper() {\n"
                "        let _ = AppliedReductionStage::new(\"test-rule-projection\", x);\n"
                "        let candidates = vec![(\"test-table-projection\", opt::x())];\n"
                "    }\n"
                "}\n"
            ),
            "docs/configuration.md": "# Configuration\n",
            "docs/optimization.md": "# Optimization\n",
            "docs/reductions.md": "# Reductions\n",
        }
        good = run_doccheck(files)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        cert_only = {"crates/tlx-sema/src/optimize/NewRuleCertificate.lean": "theorem t : True := trivial\n"}
        no_doc = run_doccheck(cert_only)
        self.assertEqual(no_doc.returncode, 0, no_doc.stdout + no_doc.stderr)

    def test_reduction_inventory_requires_all_three_owning_docs(self):
        files = {
            "crates/tlx-eval/src/model/optimization.rs": (
                "fn install() {\n"
                "    let _ = AppliedReductionStage::new(\"new-rule-projection\", x);\n"
                "}\n"
            ),
            "docs/configuration.md": "# Configuration\n",
            "docs/optimization.md": "# Optimization\n",
            "docs/reductions.md": "# Reductions\n",
        }
        control = run_doccheck(files)
        self.assertEqual(control.returncode, 1, control.stdout + control.stderr)
        self.assertIn("missing reduction rule new-rule-projection", control.stdout)
        for missing in ("docs/configuration.md", "docs/optimization.md", "docs/reductions.md"):
            with self.subTest(missing=missing):
                partial = {name: text for name, text in files.items() if name != missing}
                skipped = run_doccheck(partial)
                self.assertEqual(skipped.returncode, 0, skipped.stdout + skipped.stderr)
                self.assertNotIn("missing reduction rule", skipped.stdout)

    def test_reduction_inventory_extended_forms_and_boundaries(self):
        model_path = "crates/tlx-eval/src/model/optimization.rs"
        compose_path = "crates/tlx-sema/src/optimize/phase/compose/mod.rs"
        base_model = (
            "fn install() {\n"
            "    AppliedReductionStage::with_preserved(\n"
            "        \"new-preserved-rule\",\n"
            "        details,\n"
            "        preserved,\n"
            "        None,\n"
            "        certificate,\n"
            "    );\n"
            "}\n"
        )
        base_compose = (
            "impl SequentialProjectionResult {\n"
            "    pub fn rule_name(&self) -> &'static str {\n"
            "        if self.has_derived {\n"
            "            \"new-composed-rule\"\n"
            "        } else {\n"
            "            \"sequential-state-projection\"\n"
            "        }\n"
            "    }\n"
            "}\n"
        )
        expected = {"new-preserved-rule", "new-composed-rule", "sequential-state-projection"}
        variants = {
            "line breaks": (
                "fn install() { AppliedReductionStage\n    ::\n    with_preserved\n    (\n        "
                "\"new-preserved-rule\", details, preserved, None, certificate); }\n",
                "impl\nSequentialProjectionResult\n{\n    pub fn\nrule_name(&self) -> &'static str\n    {\n"
                "        if self.has_derived { \"new-composed-rule\" } else { \"sequential-state-projection\" }\n"
                "    }\n}\n",
                "",
            ),
            "unrelated methods": (
                base_model,
                base_compose.replace(
                    "    }\n}\n",
                    "    }\n"
                    "    pub fn other(&self) -> &'static str { \"unrelated-method-rule\" }\n"
                    "}\n"
                    "impl OtherSequentialProjectionResult {\n"
                    "    pub fn rule_name(&self) -> &'static str { \"other-impl-rule\" }\n"
                    "}\n"
                    "impl Other {\n"
                    "    pub fn rule_name(&self) -> &'static str { \"other-producer-rule\" }\n"
                    "}\n",
                ),
                "",
            ),
            "string literal decoys": (
                base_model + 'const DECOY: &str = r#"fn x() { AppliedReductionStage::with_preserved("string-fake-rule", d, p, None, c); let candidates = vec![("string-table-rule", x)]; }"#;\n',
                base_compose + 'const DECOY: &str = r#"impl SequentialProjectionResult { pub fn rule_name(&self) -> &\'static str { "string-composed-rule" } }"#;\n',
                "",
            ),
            "comments": (
                base_model + '// AppliedReductionStage::with_preserved("comment-rule", d, p, None, c)\n'
                '/* impl SequentialProjectionResult { pub fn rule_name() -> &\'static str { "comment-composed-rule" } } */\n',
                base_compose + '// "comment-composed-rule"\n/* "comment-composed-rule" */\n',
                "",
            ),
            "cfg tests": (
                base_model + '#[cfg(test)]\n#[allow(dead_code)]\nmod tests {\n'
                '    fn helper() { AppliedReductionStage::with_preserved("cfg-test-preserved-rule", d, p, None, c); }\n}\n',
                base_compose + '#[cfg(test)]\nmod tests {\n'
                '    impl SequentialProjectionResult { pub fn rule_name(&self) -> &\'static str { "cfg-test-composed-rule" } }\n}\n',
                "",
            ),
            "local initializer control": (
                base_model,
                "impl SequentialProjectionResult {\n"
                "    pub fn rule_name(&self) -> &'static str {\n"
                "        let _context = if self.has_field { \"with-field\" } else { \"no-field\" };\n"
                "        let _other = match self.has_field { true => \"with-match\", false => \"no-match\" };\n"
                "        if self.has_derived { \"new-composed-rule\" } else { \"sequential-state-projection\" }\n"
                "    }\n"
                "}\n",
                "",
            ),
            "longer hyphenated anchors": (
                base_model,
                base_compose,
                "`new-preserved-rule-longer` `new-composed-rule-longer` `sequential-state-projection-longer`\n",
            ),
        }
        for name, (model, compose, extra_docs) in variants.items():
            with self.subTest(variant=name, step="missing"):
                files = {
                    model_path: model,
                    compose_path: compose,
                    "docs/configuration.md": "# Configuration\n" + extra_docs,
                    "docs/optimization.md": "# Optimization\n" + extra_docs,
                    "docs/reductions.md": "# Reductions\n" + extra_docs,
                }
                result = run_doccheck(files)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                config_missing, docs_missing = reduction_missing(result)
                self.assertEqual(config_missing, expected)
                self.assertEqual(docs_missing, expected)
                self.assertEqual(reduction_rule_count(result), len(expected))

            with self.subTest(variant=name, step="partial repair"):
                files["docs/configuration.md"] = "# Configuration\n" + extra_docs + "new-preserved-rule\n"
                files["docs/optimization.md"] = "# Optimization\n" + extra_docs + "new-composed-rule\n"
                result = run_doccheck(files)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                config_missing, docs_missing = reduction_missing(result)
                self.assertEqual(config_missing, expected - {"new-preserved-rule"})
                self.assertEqual(docs_missing, expected - {"new-composed-rule"})
                self.assertEqual(reduction_rule_count(result), len(expected))

            with self.subTest(variant=name, step="full repair"):
                files["docs/configuration.md"] = "# Configuration\n" + extra_docs + "new-preserved-rule new-composed-rule sequential-state-projection\n"
                files["docs/reductions.md"] = "# Reductions\n" + extra_docs + "new-preserved-rule sequential-state-projection\n"
                result = run_doccheck(files)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual(reduction_missing(result), (set(), set()))
                self.assertEqual(reduction_rule_count(result), len(expected))

    def test_reduction_inventory_collects_comma_terminated_match_returns(self):
        compose_path = "crates/tlx-sema/src/optimize/phase/compose/mod.rs"
        compose = (
            "impl SequentialProjectionResult {\n"
            "    pub fn rule_name(&self) -> &'static str {\n"
            "        let count = usize::from(self.has_derived) + usize::from(self.has_erasure);\n"
            "        match (count, self.has_derived, self.has_erasure) {\n"
            "            (2, _, _) => {\n"
            "                \"match-combined-rule\"\n"
            "            },\n"
            "            (_, true, _) => \"match-derived-rule\",\n"
            "            (_, _, true) => \"match-erasure-rule\",\n"
            "            _ => \"match-field-rule\",\n"
            "        }\n"
            "    }\n"
            "}\n"
        )
        expected = {
            "match-combined-rule",
            "match-derived-rule",
            "match-erasure-rule",
            "match-field-rule",
        }
        base = {
            compose_path: compose,
            "docs/configuration.md": "# Configuration\n",
            "docs/optimization.md": "# Optimization\n",
            "docs/reductions.md": "# Reductions\n",
        }

        missing = run_doccheck(base)
        self.assertEqual(missing.returncode, 1, missing.stdout + missing.stderr)
        config_missing, docs_missing = reduction_missing(missing)
        self.assertEqual(config_missing, expected)
        self.assertEqual(docs_missing, expected)
        self.assertEqual(reduction_rule_count(missing), len(expected))

        partial = dict(base)
        partial["docs/configuration.md"] = "# Configuration\n" + "match-combined-rule match-derived-rule\n"
        partial["docs/optimization.md"] = "# Optimization\n" + "match-erasure-rule\n"
        partial["docs/reductions.md"] = "# Reductions\n" + "match-field-rule\n"
        result = run_doccheck(partial)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        config_missing, docs_missing = reduction_missing(result)
        self.assertEqual(config_missing, {"match-erasure-rule", "match-field-rule"})
        self.assertEqual(docs_missing, {"match-combined-rule", "match-derived-rule"})
        self.assertEqual(reduction_rule_count(result), len(expected))

        one_missing = dict(base)
        one_missing["docs/configuration.md"] = "# Configuration\n" + "match-combined-rule match-derived-rule match-erasure-rule\n"
        one_missing["docs/optimization.md"] = "# Optimization\n" + "match-combined-rule match-derived-rule match-erasure-rule match-field-rule\n"
        result = run_doccheck(one_missing)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        config_missing, docs_missing = reduction_missing(result)
        self.assertEqual(config_missing, {"match-field-rule"})
        self.assertEqual(docs_missing, set())
        self.assertEqual(reduction_rule_count(result), len(expected))

        repaired = dict(one_missing)
        repaired["docs/configuration.md"] = "# Configuration\n" + " ".join(sorted(expected)) + "\n"
        result = run_doccheck(repaired)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(reduction_missing(result), (set(), set()))
        self.assertEqual(reduction_rule_count(result), len(expected))

    def test_reduction_inventory_collects_tail_after_semicolon_free_guard(self):
        compose_path = "crates/tlx-sema/src/optimize/phase/compose/mod.rs"
        compose = (
            "impl SequentialProjectionResult {\n"
            "    pub fn rule_name(&self) -> &'static str {\n"
            "        let count = usize::from(self.has_derived) + usize::from(self.has_erasure) + usize::from(self.has_field);\n"
            "        if count < 2 {\n"
            "            if self.has_derived { return \"derived-state-projection\"; }\n"
            "            if self.has_erasure { return \"unobserved-state-projection\"; }\n"
            "            return \"phase-field-projection\";\n"
            "        }\n"
            "        \"sequential-state-projection\"\n"
            "    }\n"
            "}\n"
        )
        expected = {
            "derived-state-projection",
            "unobserved-state-projection",
            "phase-field-projection",
            "sequential-state-projection",
        }
        base = {
            compose_path: compose,
            "docs/configuration.md": "# Configuration\n",
            "docs/optimization.md": "# Optimization\n",
            "docs/reductions.md": "# Reductions\n",
        }

        missing = run_doccheck(base)
        self.assertEqual(missing.returncode, 1, missing.stdout + missing.stderr)
        config_missing, docs_missing = reduction_missing(missing)
        self.assertEqual(config_missing, expected)
        self.assertEqual(docs_missing, expected)
        self.assertEqual(reduction_rule_count(missing), len(expected))

        partial = dict(base)
        partial["docs/configuration.md"] = "# Configuration\n" + " ".join(sorted(expected - {"sequential-state-projection"})) + "\n"
        partial["docs/optimization.md"] = "# Optimization\n" + " ".join(sorted(expected - {"sequential-state-projection"})) + "\n"
        result = run_doccheck(partial)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        config_missing, docs_missing = reduction_missing(result)
        self.assertEqual(config_missing, {"sequential-state-projection"})
        self.assertEqual(docs_missing, {"sequential-state-projection"})
        self.assertEqual(reduction_rule_count(result), len(expected))

        repaired = dict(partial)
        repaired["docs/configuration.md"] = "# Configuration\n" + " ".join(sorted(expected)) + "\n"
        repaired["docs/optimization.md"] = "# Optimization\n" + " ".join(sorted(expected)) + "\n"
        result = run_doccheck(repaired)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(reduction_missing(result), (set(), set()))
        self.assertEqual(reduction_rule_count(result), len(expected))

    def test_reduction_inventory_collects_current_production_producers(self):
        root = Path(__file__).resolve().parents[2]
        model_text = (root / "crates/tlx-eval/src/model/optimization.rs").read_text()
        compose_text = (root / "crates/tlx-sema/src/optimize/phase/compose/mod.rs").read_text()
        files = {
            "crates/tlx-eval/src/model/optimization.rs": model_text,
            "crates/tlx-sema/src/optimize/phase/compose/mod.rs": compose_text,
            "docs/configuration.md": "# Configuration\n",
            "docs/optimization.md": "# Optimization\n",
            "docs/reductions.md": "# Reductions\n",
        }
        result = run_doccheck(files)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        config_missing, docs_missing = reduction_missing(result)
        expected = (reduction_inventory.extract_rules(model_text)
                    | reduction_inventory.extract_composed_rules(compose_text))
        self.assertTrue({
            "keyed-symmetry",
            "sequential-state-projection",
            "derived-state-projection",
            "unobserved-state-projection",
            "phase-field-projection",
        } <= expected)
        self.assertEqual(config_missing, expected)
        self.assertEqual(docs_missing, expected)
        self.assertEqual(reduction_rule_count(result), len(expected))

    def test_check_library_does_not_change_cwd(self):
        original = os.getcwd()
        with tempfile.TemporaryDirectory(prefix="tlx-doccheck-lib-") as tmp:
            root = Path(tmp)
            for name, text in fixture_files({}).items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            self.assertEqual(doccheck.check(root), [])
            self.assertEqual(os.getcwd(), original)
            bad = root / "README.md"
            bad.write_text(f"use {MISSING}\n")
            self.assertTrue(any(MISSING in p for p in doccheck.check(root)))
            self.assertEqual(os.getcwd(), original)


if __name__ == "__main__":
    unittest.main()
