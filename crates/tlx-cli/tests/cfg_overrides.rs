//! End-to-end CLI regression tests for `.cfg` constant bindings, overrides,
//! arity checks, and evaluator static analysis (S-2, S-4, S-5, E-4, E-8).

fn run_spec(tag: &str, name: &str, tla: &str, cfg: &str, extra_args: &[&str]) -> (i32, String, String) {
    run_spec_files(tlx_testkit::tlx!(), tag, name, &[(&format!("{name}.tla"), tla)], cfg, extra_args, &[])
}

fn run_spec_files(
    mut cmd: tlx_testkit::cli::Tlx,
    tag: &str,
    name: &str,
    files: &[(&str, &str)],
    cfg: &str,
    extra_args: &[&str],
    envs: &[(&str, &str)],
) -> (i32, String, String) {
    let dir = tlx_testkit::TempDir::new(tag);
    for (fname, body) in files {
        dir.write(fname, body);
    }
    let tla_path = dir.join(format!("{name}.tla"));
    let _cfg_path = dir.write(&format!("{name}.cfg"), cfg);
    cmd.arg("check").arg(&tla_path).args(extra_args).envs(envs.iter().copied()).dir(&dir);
    let out = cmd.run();
    (out.code, out.stdout, out.stderr)
}

#[test]
fn dup_const_age_optimize_finds_violation() {
    let tla = r#"---- MODULE DupConstAge ----
EXTENDS Naturals
CONSTANT Delay
VARIABLES clock, records, dropped
Empty == [status |-> "empty", payload |-> ""]
Init == clock = 0 /\ records = [k \in {1} |-> Empty] /\ dropped = FALSE
Tick == clock' = clock + 1 /\ UNCHANGED <<records, dropped>>
Put  == records' = [records EXCEPT ![1] = [created |-> clock, payload |-> "x"]]
        /\ UNCHANGED <<clock, dropped>>
Drop == records[1] # Empty /\ records[1].created + Delay <= clock
        /\ records' = [records EXCEPT ![1] = Empty]
        /\ dropped' = TRUE /\ UNCHANGED clock
Next == Tick \/ Put \/ Drop
Inv  == ~dropped
====
"#;
    let cfg = "\
INIT Init
NEXT Next
INVARIANT Inv
CONSTANT Delay = 0
CONSTANT Delay = 2
";
    for extra in [&["-tlc"][..], &["-optimize"][..]] {
        let (code, stdout, stderr) = run_spec("dup-const-age", "DupConstAge", tla, cfg, extra);
        assert_eq!(code, 12, "mode {extra:?}: stdout={stdout}\nstderr={stderr}");
        assert!(stdout.contains("Invariant Inv is violated"), "mode {extra:?}: stdout={stdout}");
    }
}

#[test]
fn const_act_memo_finds_action_property_violation() {
    let tla = r#"---- MODULE ConstActMemo ----
CONSTANT Act(_)
VARIABLE x
MyAct(n) == x' = n
StepOk == Act(1)
Init == x = 0
Next == x = 0 /\ x' \in {1, 2}
Prop == [][StepOk]_x
====
"#;
    let cfg = "\
CONSTANT Act <- MyAct
INIT Init
NEXT Next
PROPERTY Prop
CHECK_DEADLOCK FALSE
";
    for extra in [&[][..], &["-tlc"][..]] {
        let (code, stdout, stderr) = run_spec("const-act-memo", "ConstActMemo", tla, cfg, extra);
        assert_eq!(code, 13, "mode {extra:?}: stdout={stdout}\nstderr={stderr}");
        assert!(stdout.contains("Action property Prop is violated"), "mode {extra:?}: stdout={stdout}");
    }
}

#[test]
fn const_act_by_name_and_higher_order_and_recursion() {
    // Wrap(v) == Act(v) must be marked def_by_name so Wrap(x) passes `x` by name
    // when MyAct primes its argument (`v' = 1`). Higher-order ApplyOp(Act) must
    // also not be cached as constant or state-level.
    let tla = r#"---- MODULE ConstActHo ----
CONSTANT Act(_)
VARIABLE x
MyAct(v) == v' = 1
Wrap(v) == Act(v)
ApplyOp(F(_)) == F(x)
StepOk == ApplyOp(Act)
Init == x = 0
Next == (x = 0 /\ Wrap(x)) \/ (x = 0 /\ x' = 2)
Prop == [][StepOk]_x
====
"#;
    let cfg = "\
CONSTANT Act <- MyAct
INIT Init
NEXT Next
PROPERTY Prop
CHECK_DEADLOCK FALSE
";
    let (code, stdout, stderr) = run_spec("const-act-ho", "ConstActHo", tla, cfg, &["-tlc"]);
    assert_eq!(code, 13, "stdout={stdout}\nstderr={stderr}");
    assert!(stdout.contains("Action property Prop is violated"), "stdout={stdout}");

    // Recursion through `CONSTANT Rec(_) <- F` must be detected by `collect_def_refs`
    // so the depth guard triggers cleanly instead of overflowing the stack.
    let rec_tla = r#"---- MODULE ConstRecCycle ----
EXTENDS Naturals
CONSTANT Rec(_)
VARIABLE x
F(n) == Rec(n + 1)
Init == x = F(0)
Next == UNCHANGED x
====
"#;
    let rec_cfg = "CONSTANT Rec <- F\nINIT Init\nNEXT Next\n";
    let (code, stdout, stderr) = run_spec("const-rec-cycle", "ConstRecCycle", rec_tla, rec_cfg, &["-tlc"]);
    assert_ne!(code, 0, "infinite recursion via <- must fail cleanly, stdout={stdout}\nstderr={stderr}");
    assert_ne!(code, 101, "must not panic/overflow: stdout={stdout}\nstderr={stderr}");
}

#[test]
fn def_value_var_and_alias_override() {
    let tla = r#"---- MODULE DefValueVar ----
VARIABLE x
V == x
A == [x |-> x]
Init == V = 0 /\ x = 1
Next == UNCHANGED x
Inv  == x = 0
====
"#;
    let cfg = "\
CONSTANT V = 0
INIT Init
NEXT Next
INVARIANT Inv
";
    for extra in [&[][..], &["-tlc"][..]] {
        let (code, stdout, stderr) = run_spec("def-value-var", "DefValueVar", tla, cfg, extra);
        assert_eq!(code, 12, "mode {extra:?}: stdout={stdout}\nstderr={stderr}");
        assert!(stdout.contains("Invariant Inv is violated"), "mode {extra:?}: stdout={stdout}");
    }

    // Value-overriding ALIAS must not bypass def_value via alias_record.
    let alias_cfg = "\
CONSTANT V = 0
CONSTANT A = 99
INIT Init
NEXT Next
INVARIANT Inv
ALIAS A
";
    let (code, stdout, stderr) = run_spec("def-value-alias", "DefValueVar", tla, alias_cfg, &["-tlc"]);
    assert_eq!(code, 12, "stdout={stdout}\nstderr={stderr}");
    assert!(stdout.contains("Invariant Inv is violated"), "stdout={stdout}");
}

#[test]
fn const_subst_arity_and_section_targets() {
    let tla = r#"---- MODULE ConstSubstArity ----
CONSTANT F(_, _)
VARIABLE x
G(a) == a
Init == x = F(10, 20)
Next == UNCHANGED x
====
"#;
    let cfg = "\
CONSTANT F <- G
INIT Init
NEXT Next
";
    let (code, stdout, stderr) = run_spec("const-subst-arity", "ConstSubstArity", tla, cfg, &["-tlc"]);
    assert_eq!(code, 151, "stdout={stdout}\nstderr={stderr}");
    assert!(stdout.contains("different number of arguments"), "stdout={stdout}");

    // `_POSSIBLE` and `POSTCONDITION` targeting a `CONSTANT` substituted via `<-`
    // (must follow `subst_target` rather than failing `root_def` lookup).
    let post_tla = r#"---- MODULE SubstPossiblePost ----
EXTENDS TLC
CONSTANT Poss, Post
VARIABLE x
RealPoss == TRUE \/ (x = 1)
RealPost == TRUE \/ (TLCGet("distinct") = 2)
Init == x = 0
Next == x = 0 /\ x' = 1
====
"#;
    let post_cfg = "\
CONSTANT Poss <- RealPoss
CONSTANT Post <- RealPost
INIT Init
NEXT Next
_POSSIBLE Poss
POSTCONDITION Post
CHECK_DEADLOCK FALSE
";
    let (code, stdout, stderr) = run_spec("subst-poss-post", "SubstPossiblePost", post_tla, post_cfg, &["-tlc"]);
    assert_eq!(code, 0, "stdout={stdout}\nstderr={stderr}");

    // `INVARIANT` targeting a 1-arg constant substituted by a 1-arg operator -> exit 151.
    let inv_tla = r#"---- MODULE SubstInvArity ----
CONSTANT P(_)
VARIABLE x
G(a) == a = 0
Init == x = 0
Next == UNCHANGED x
====
"#;
    let inv_cfg = "CONSTANT P <- G\nINIT Init\nNEXT Next\nINVARIANT P\n";
    let (code, stdout, stderr) = run_spec("subst-inv-arity", "SubstInvArity", inv_tla, inv_cfg, &["-tlc"]);
    assert_eq!(code, 151, "stdout={stdout}\nstderr={stderr}");
    assert!(stdout.contains("requires arguments"), "stdout={stdout}");
}

#[test]
fn fold_redirect_respects_subst_override() {
    let tla = r#"---- MODULE FoldRedirect ----
EXTENDS Naturals, Sequences, Folds
VARIABLE x
Pick(T) == CHOOSE v \in T : TRUE
PickMax(T) == CHOOSE v \in T : \A u \in T : v >= u
Init == x = MapThenFoldSet(LAMBDA a, b : Append(b, a), <<>>, LAMBDA v : v, Pick, {1, 2})
Next == UNCHANGED x
Inv  == x = <<2, 1>>
====
"#;
    let cfg = "\
CONSTANT Pick <- PickMax
INIT Init
NEXT Next
INVARIANT Inv
";
    for extra in [&[][..], &["-tlc"][..]] {
        let (code, stdout, stderr) = run_spec("fold-redirect", "FoldRedirect", tla, cfg, extra);
        assert_eq!(code, 12, "mode {extra:?}: stdout={stdout}\nstderr={stderr}");
        assert!(stdout.contains("Invariant Inv is violated"), "mode {extra:?}: stdout={stdout}");
    }
}

#[test]
fn pure_operator_override_certifies_optimize_and_symmetry() {
    let tla = r#"---- MODULE OverrideCertify ----
EXTENDS Naturals
CONSTANT Nodes, Limit
VARIABLE state, tag
Ok(n) == state[n] < Limit
Bound(n) == state[n] < Limit + 1
Init == state = [n \in Nodes |-> 0] /\ tag = 0
Next == \E n \in Nodes : Ok(n) /\ state' = [state EXCEPT ![n] = state[n] + 1] /\ tag' = tag
Inv == \A n \in Nodes : state[n] <= Limit + 1
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANTS\n  Nodes = {n1, n2}\n  Limit = 2\n  Ok <- Bound\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::new("override-certify");
    let tla_path = dir.write("OverrideCertify.tla", tla);
    dir.write("OverrideCertify.cfg", cfg);

    let mut counts = Vec::new();
    for (tier, args) in [
        ("baseline", &["-tlc", "-interp"][..]),
        ("interp-noautosym", &["-interp", "-optimize", "-noautosymmetry"][..]),
        ("interp", &["-interp", "-optimize"][..]),
        ("compiled", &["-compile", "-optimize"][..]),
    ] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check(&tla_path)
            .args(args)
            .env("TLX_PROOF_DIR", dir.join(format!("proofs-{tier}")))
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(std::time::Duration::from_secs(60));
        let out = cmd.run();
        assert_eq!(out.code, 0, "{tier}: {}", out.text());
        let line = out.stdout.lines().find(|l| l.contains(" distinct states found")).unwrap_or_default().to_string();
        counts.push((tier, line));
        let cert = std::fs::read_dir(dir.join(format!("proofs-{tier}")))
            .into_iter()
            .flatten()
            .flatten()
            .map(|e| std::fs::read_to_string(e.path().join("Optimization.lean")).unwrap_or_default())
            .collect::<Vec<_>>()
            .join("\n");
        if tier != "baseline" {
            assert!(cert.contains("theorem certificate_with_overrides"), "{tier}: override obligation missing");
        }
        if matches!(tier, "interp" | "compiled") {
            assert!(out.stdout.contains("Permutations(Nodes)"), "{tier}: expected certified Permutations(Nodes) symmetry: {}", out.stdout);
        }
    }
    let distinct = |tier: &str| {
        let line = &counts.iter().find(|(t, _)| *t == tier).unwrap().1;
        line.split(" distinct states found").next().unwrap().rsplit(' ').next().unwrap().parse::<u64>().unwrap()
    };
    let base = distinct("baseline");
    assert_eq!(base, 16, "expected 4x4 overridden states (un-overridden Limit=2 would be 9): {counts:?}");
    assert_eq!(distinct("interp-noautosym"), base, "projection-only -optimize changed the distinct count: {counts:?}");
    assert_eq!(distinct("interp"), 10, "expected 10 S_2 orbits of 0..3 x 0..3 under Ok <- Bound: {counts:?}");
    assert_eq!(distinct("compiled"), 10, "compiled -optimize must match interp symmetry-reduced count: {counts:?}");
}

#[test]
fn cfg_subst_targets_match_across_modes_and_backends() {
    let sub = r#"---- MODULE SubMod ----
SubVal == 1
SubUse == SubVal
====
"#;
    let imp = r#"---- MODULE ImpMod ----
ImpBase == 10
====
"#;
    let root = r#"---- MODULE SubstMatrix ----
EXTENDS Naturals, SubMod
INSTANCE ImpMod
CONSTANTS C, AliasC, BinOp(_, _), NullAlias
VARIABLE x
S == INSTANCE SubMod
AltVal == 2
AltAdd(a, b) == a + b + 1
Init == x = C + AliasC + NullAlias + S!SubVal + S!SubUse
Next == x < 28 /\ x' = BinOp(x, 1)
InvPlain == x \in {23, 25, 27, 29}
InvScoped == x \in {24, 26, 28}
====
"#;
    let files = [("SubMod.tla", sub), ("ImpMod.tla", imp), ("SubstMatrix.tla", root)];

    // Duplicate assignment (`C = 1` then `C = 5`), renamed alias from plain assigned constant
    // (`AliasC <- C`), parameterized redirect executed in Next (`BinOp <- AltAdd`), imported
    // nullary redirect (`NullAlias <- ImpBase`), and plain D-23 redirect (`SubVal <- AltVal`:
    // S!SubVal = 1, S!SubUse = 2). Trajectory: 23 -> 25 -> 27 -> 29 (4 distinct states).
    let plain_cfg = "\
CONSTANT C = 1
CONSTANT C = 5
CONSTANT AliasC <- C
CONSTANT BinOp <- AltAdd
CONSTANT NullAlias <- ImpBase
CONSTANT SubVal <- AltVal
INIT Init
NEXT Next
INVARIANT InvPlain
CHECK_DEADLOCK FALSE
";
    // Same, with module-scoped `SubVal <- [SubMod] AltVal` overriding S!SubVal as well:
    // Trajectory: 24 -> 26 -> 28 (3 distinct states).
    let scoped_cfg = "\
CONSTANT C = 1
CONSTANT C = 5
CONSTANT AliasC <- C
CONSTANT BinOp <- AltAdd
CONSTANT NullAlias <- ImpBase
CONSTANT SubVal <- [SubMod] AltVal
INIT Init
NEXT Next
INVARIANT InvScoped
CHECK_DEADLOCK FALSE
";

    // Exercise interpreter, interpreter probe (`compile`), forced compiled execution across
    // closure/JIT/C (`TLX_PRERUN_REUSE=0`), paranoid cross-checking, and explicit non-reuse.
    let backends: &[(&str, &[&str], &[(&str, &str)], Option<&str>)] = &[
        ("interp", &["-interp"], &[], None),
        ("compile", &["-compile"], &[("TLX_PROBE_MS", "1000")], Some("compile: interpreter probe:")),
        ("closure", &["-compile"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")], Some("1/1 actions lowered")),
        (
            "jit",
            &["-compile"],
            &[("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1"), ("TLX_PRERUN_REUSE", "0")],
            Some("compile: native code: 1/1 actions, 1/1 invariants, Init"),
        ),
        (
            "c-sync",
            &["-compile"],
            &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")],
            Some("compile: native code: 1/1 actions, 1/1 invariants, Init"),
        ),
        ("paranoid", &["-compile"], &[("TLX_PARANOID", "1")], Some("compile: native code: 1/1 actions, 1/1 invariants, Init")),
        ("no-prerun-reuse", &["-compile"], &[("TLX_PRERUN_REUSE", "0")], Some("compile: native code: 1/1 actions, 1/1 invariants, Init")),
    ];

    for (case_name, cfg, expected_states) in [("plain", plain_cfg, 4usize), ("scoped", scoped_cfg, 3usize)] {
        for (mode_name, mode_args) in [("tlc", &["-tlc", "-workers", "1"][..]), ("default", &["-workers", "1"][..])] {
            for (backend_name, tier_args, envs, expected_exec) in backends {
                let mut args: Vec<&str> = Vec::new();
                args.extend_from_slice(mode_args);
                args.extend_from_slice(tier_args);
                let (code, stdout, stderr) = run_spec_files(
                    tlx_testkit::tlx_default!(),
                    &format!("subst-matrix-{case_name}-{mode_name}-{backend_name}"),
                    "SubstMatrix",
                    &files,
                    cfg,
                    &args,
                    envs,
                );
                assert_eq!(code, 0, "{case_name}/{mode_name}/{backend_name}: stdout={stdout}\nstderr={stderr}");
                if let Some(marker) = expected_exec {
                    assert!(
                        stdout.contains(marker),
                        "{case_name}/{mode_name}/{backend_name}: expected execution marker {marker:?} in stdout={stdout}"
                    );
                }
                if mode_name == "tlc" {
                    assert!(
                        !stdout.contains("Optimizations:"),
                        "{case_name}/{mode_name}/{backend_name}: unexpected default opt line in stdout={stdout}"
                    );
                    let expected_counts = format!("{expected_states} states generated, {expected_states} distinct states found");
                    let expected_depth = format!("The depth of the complete state graph search is {expected_states}.");
                    assert!(stdout.contains(&expected_counts), "{case_name}/{mode_name}/{backend_name}: stdout={stdout}");
                    assert!(stdout.contains(&expected_depth), "{case_name}/{mode_name}/{backend_name}: stdout={stdout}");
                } else {
                    assert!(
                        stdout.contains("Optimizations:"),
                        "{case_name}/{mode_name}/{backend_name}: expected default-mode optimization line in stdout={stdout}"
                    );
                }
            }
        }
    }
}

#[test]
fn cfg_subst_validation_rejects_missing_module_chaining_and_arity() {
    let sub = r#"---- MODULE SubMod ----
EXTENDS Naturals
SubNull == 1
SubOther == 2
SubBin(a, b) == a + b
====
"#;
    let root = r#"---- MODULE SubstErrors ----
EXTENDS Naturals, SubMod
CONSTANTS C, D, BinC(_, _)
VARIABLE x
AltNull == 10
AltBin(a, b) == a + b
Init == x = SubNull
Next == UNCHANGED x
====
"#;
    let files = [("SubMod.tla", sub), ("SubstErrors.tla", root)];

    let cases: &[(&str, &str, &str)] = &[
        (
            "missing-mod",
            "CONSTANT C = 1\nCONSTANT D = 2\nCONSTANT BinC <- AltBin\nCONSTANT SubNull <- [NoSuchMod] AltNull\nINIT Init\nNEXT Next\n",
            "NoSuchMod",
        ),
        (
            "plain-chain",
            "CONSTANT C <- D\nCONSTANT D <- AltNull\nCONSTANT BinC <- AltBin\nINIT Init\nNEXT Next\n",
            "after already appearing",
        ),
        (
            "scoped-chain",
            "CONSTANT C = 1\nCONSTANT D = 2\nCONSTANT BinC <- AltBin\nCONSTANT SubNull <- [SubMod] SubOther\nCONSTANT SubOther <- [SubMod] AltNull\nINIT Init\nNEXT Next\n",
            "after already appearing",
        ),
        (
            "scoped-arity",
            "CONSTANT C = 1\nCONSTANT D = 2\nCONSTANT BinC <- AltBin\nCONSTANT SubBin <- [SubMod] AltNull\nINIT Init\nNEXT Next\n",
            "different number of arguments",
        ),
        (
            "unknown-rhs",
            "CONSTANT C <- MissingRhs\nCONSTANT D = 2\nCONSTANT BinC <- AltBin\nINIT Init\nNEXT Next\n",
            "MissingRhs",
        ),
    ];

    for (tag, cfg, needle) in cases {
        let (code, stdout, stderr) =
            run_spec_files(tlx_testkit::tlx!(), &format!("subst-err-{tag}"), "SubstErrors", &files, cfg, &["-tlc"], &[]);
        assert_eq!(code, 151, "{tag}: stdout={stdout}\nstderr={stderr}");
        assert!(stdout.contains(needle) || stderr.contains(needle), "{tag}: expected {needle:?} in stdout={stdout}\nstderr={stderr}");
    }
}

/// Shared execution matrix covering interpreter, probe, closure, JIT, sync C,
/// paranoid cross-check, and forced non-reuse compiled runs (CODE-19).
const VALUE_SUBST_BACKENDS: &[(&str, &[&str], &[(&str, &str)], Option<&str>)] = &[
    ("interp", &["-interp"], &[], None),
    ("compile-probe", &["-compile"], &[("TLX_PROBE_MS", "1000")], Some("compile: interpreter probe:")),
    ("closure", &["-compile"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")], Some("actions lowered")),
    ("jit", &["-compile"], &[("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1"), ("TLX_PRERUN_REUSE", "0")], Some("compile: native code:")),
    ("c-sync", &["-compile"], &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")], Some("compile: native code:")),
    ("paranoid", &["-compile"], &[("TLX_PARANOID", "1")], Some("compile: native code:")),
    ("compile-default", &["-compile"], &[], None),
    ("no-prerun-reuse", &["-compile"], &[("TLX_PRERUN_REUSE", "0")], Some("compile: native code:")),
];

fn assert_matrix_case(
    tag: &str,
    name: &str,
    files: &[(&str, &str)],
    cfg: &str,
    expected_code: i32,
    expected_tlc_counts: Option<(usize, usize, usize)>,
    require_zero_interp_ir: bool,
) {
    for (mode_name, mode_args) in [("tlc", &["-tlc", "-workers", "1"][..]), ("default", &["-workers", "1"][..])] {
        for (backend_name, tier_args, envs, expected_exec) in VALUE_SUBST_BACKENDS {
            let mut args: Vec<&str> = Vec::new();
            args.extend_from_slice(mode_args);
            args.extend_from_slice(tier_args);
            let (code, stdout, stderr) = run_spec_files(
                tlx_testkit::tlx_default!(),
                &format!("valsubst-{tag}-{mode_name}-{backend_name}"),
                name,
                files,
                cfg,
                &args,
                envs,
            );
            assert_eq!(code, expected_code, "{tag}/{mode_name}/{backend_name}: stdout={stdout}\nstderr={stderr}");
            if let Some(marker) = expected_exec {
                assert!(
                    stdout.contains(marker),
                    "{tag}/{mode_name}/{backend_name}: expected execution marker {marker:?} in stdout={stdout}"
                );
            }
            if require_zero_interp_ir && matches!(*backend_name, "closure" | "jit" | "c-sync" | "no-prerun-reuse") {
                assert!(
                    stdout.contains("0 interpreter)"),
                    "{tag}/{mode_name}/{backend_name}: expected fully lowered IR (0 interpreter) in stdout={stdout}"
                );
            }
            if mode_name == "tlc" {
                if let Some((gen, dist, depth)) = expected_tlc_counts {
                    let counts = format!("{gen} states generated, {dist} distinct states found");
                    let dline = format!("The depth of the complete state graph search is {depth}.");
                    assert!(stdout.contains(&counts), "{tag}/{mode_name}/{backend_name}: expected {counts:?} in stdout={stdout}");
                    assert!(stdout.contains(&dline), "{tag}/{mode_name}/{backend_name}: expected {dline:?} in stdout={stdout}");
                }
            }
        }
    }
}

#[test]
fn cfg_value_subst_binary_and_multi_arity_across_modes_and_backends() {
    let bin_tla = r#"---- MODULE BinSubst ----
CONSTANT C
VARIABLE x
F(a, b) == a = b
Init == x = 0
Next == F(0, 1) /\ x' = 1
====
"#;
    let bin_files = [("BinSubst.tla", bin_tla)];
    assert_matrix_case(
        "bin-false",
        "BinSubst",
        &bin_files,
        "CONSTANT C = TRUE\nCONSTANT F <- FALSE\nINIT Init\nNEXT Next\n",
        11,
        Some((1, 1, 1)),
        true,
    );
    assert_matrix_case(
        "bin-true",
        "BinSubst",
        &bin_files,
        "CONSTANT C = TRUE\nCONSTANT F <- TRUE\nINIT Init\nNEXT Next\n",
        0,
        Some((3, 2, 2)),
        true,
    );
    assert_matrix_case(
        "bin-const-true",
        "BinSubst",
        &bin_files,
        "CONSTANT C = TRUE\nCONSTANT F <- C\nINIT Init\nNEXT Next\n",
        0,
        Some((3, 2, 2)),
        true,
    );

    // Zero, unary, ternary operators + parameterized constant + non-constant state argument.
    let arity_tla = r#"---- MODULE AritySubst ----
CONSTANT C, P(_, _)
VARIABLE x
F0 == x = 99
F1(a) == a = 99
F3(a, b, c) == a = 99 /\ b = 99 /\ c = 99
Init == x = 0
Next == F0 /\ F1(x) /\ F3(x, 1, 2) /\ P(x, 1) /\ x' = 1
====
"#;
    let arity_files = [("AritySubst.tla", arity_tla)];
    assert_matrix_case(
        "arity-all-true",
        "AritySubst",
        &arity_files,
        "CONSTANT C = TRUE\nCONSTANT F0 <- TRUE\nCONSTANT F1 <- C\nCONSTANT F3 <- TRUE\nCONSTANT P <- C\nINIT Init\nNEXT Next\n",
        0,
        Some((3, 2, 2)),
        true,
    );
    assert_matrix_case(
        "arity-tri-false",
        "AritySubst",
        &arity_files,
        "CONSTANT C = TRUE\nCONSTANT F0 <- TRUE\nCONSTANT F1 <- TRUE\nCONSTANT F3 <- FALSE\nCONSTANT P <- TRUE\nINIT Init\nNEXT Next\n",
        11,
        Some((1, 1, 1)),
        true,
    );
    assert_matrix_case(
        "arity-param-const-false",
        "AritySubst",
        &arity_files,
        "CONSTANT C = TRUE\nCONSTANT F0 <- TRUE\nCONSTANT F1 <- TRUE\nCONSTANT F3 <- TRUE\nCONSTANT P <- FALSE\nINIT Init\nNEXT Next\n",
        11,
        Some((1, 1, 1)),
        true,
    );
}

#[test]
fn cfg_value_subst_scoped_boolean_unused_arg_and_sections() {
    // Module-scoped `F <- [M] FALSE`, `F <- [M] TRUE`, `F <- [M] C`.
    let m_tla = r#"---- MODULE M ----
F(a, b) == a = b
====
"#;
    let root_m = r#"---- MODULE ScopedVal ----
EXTENDS M
CONSTANT C
VARIABLE x
I == INSTANCE M
Init == x = 0
Next == I!F(0, 1) /\ x' = 1
====
"#;
    let m_files = [("M.tla", m_tla), ("ScopedVal.tla", root_m)];
    assert_matrix_case(
        "scoped-false",
        "ScopedVal",
        &m_files,
        "CONSTANT C = TRUE\nCONSTANT F <- [M] FALSE\nINIT Init\nNEXT Next\n",
        11,
        Some((1, 1, 1)),
        true,
    );
    assert_matrix_case(
        "scoped-true",
        "ScopedVal",
        &m_files,
        "CONSTANT C = TRUE\nCONSTANT F <- [M] TRUE\nINIT Init\nNEXT Next\n",
        0,
        Some((3, 2, 2)),
        true,
    );
    assert_matrix_case(
        "scoped-const",
        "ScopedVal",
        &m_files,
        "CONSTANT C = TRUE\nCONSTANT F <- [M] C\nINIT Init\nNEXT Next\n",
        0,
        Some((3, 2, 2)),
        true,
    );

    // `D <- BOOLEAN` with `x \in D`.
    let bool_tla = r#"---- MODULE BoolDomain ----
CONSTANT D
VARIABLE x
Init == x \in D
Next == UNCHANGED x
Inv == x \in {FALSE, TRUE}
====
"#;
    let bool_files = [("BoolDomain.tla", bool_tla)];
    assert_matrix_case(
        "const-boolean",
        "BoolDomain",
        &bool_files,
        "CONSTANT D <- BOOLEAN\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        0,
        Some((4, 2, 1)),
        true,
    );

    // Unused failing argument (`Head(<<>>)` and dynamic `Head(s)`) must not be evaluated when
    // replaced by TRUE, across operator defs, parameterized constants, and higher-order calls.
    let unused_tla = r#"---- MODULE UnusedArg ----
EXTENDS Sequences
CONSTANT PC(_)
VARIABLE x, s
F(a) == a = 0
Apply(Op(_)) == Op(Head(<<>>))
Inv == x = 99
Prop == x = 99
Constr == x = 99
ActConstr == x' = 99
Init == x = 0 /\ s = <<>>
Next == F(Head(<<>>)) /\ F(Head(s)) /\ PC(Head(<<>>)) /\ Apply(F) /\ x' = 1 /\ s' = s
====
"#;
    let unused_files = [("UnusedArg.tla", unused_tla)];
    assert_matrix_case(
        "unused-arg-and-true-sections",
        "UnusedArg",
        &unused_files,
        "\
CONSTANT F <- TRUE
CONSTANT PC <- TRUE
CONSTANT Inv <- TRUE
CONSTANT Prop <- TRUE
CONSTANT Constr <- TRUE
CONSTANT ActConstr <- TRUE
INIT Init
NEXT Next
INVARIANT Inv
PROPERTY Prop
CONSTRAINT Constr
ACTION_CONSTRAINT ActConstr
",
        0,
        Some((3, 2, 2)),
        true,
    );
}

#[test]
fn cfg_value_subst_rejects_operator_arity_mismatch_unknown_rhs_and_native_ho() {
    let tla = r#"---- MODULE SubstReject ----
EXTENDS Sequences
CONSTANT UnboundC
VARIABLE x
Other == TRUE
F(a, b) == a = b
G(a) == a = 1
Init == x = 0
Next == F(0, 1) /\ x' = 1
====
"#;
    // Genuine 0-ary user operator `Other == TRUE` substituted for binary `F` -> exit 151.
    let (code, stdout, stderr) = run_spec(
        "reject-user-op-arity",
        "SubstReject",
        tla,
        "CONSTANT UnboundC = 1\nCONSTANT F <- Other\nINIT Init\nNEXT Next\n",
        &["-tlc"],
    );
    assert_eq!(code, 151, "stdout={stdout}\nstderr={stderr}");
    assert!(stdout.contains("different number of arguments"), "stdout={stdout}");

    // Unknown RHS -> exit 151.
    let (code, stdout, stderr) = run_spec(
        "reject-unknown-rhs",
        "SubstReject",
        tla,
        "CONSTANT UnboundC = 1\nCONSTANT F <- NoSuchName\nINIT Init\nNEXT Next\n",
        &["-tlc"],
    );
    assert_eq!(code, 151, "stdout={stdout}\nstderr={stderr}");
    assert!(stdout.contains("NoSuchName"), "stdout={stdout}");

    // Substituted FALSE as INVARIANT and substituted TRUE as INIT -> exit 151.
    for (tag, cfg) in [
        ("inv-false", "CONSTANT UnboundC = 1\nCONSTANT Other <- FALSE\nINIT Init\nNEXT Next\nINVARIANT Other\n"),
        ("init-true", "CONSTANT UnboundC = 1\nCONSTANT Init <- TRUE\nINIT Init\nNEXT Next\n"),
    ] {
        let (code, stdout, stderr) = run_spec(tag, "SubstReject", tla, cfg, &["-tlc"]);
        assert_eq!(code, 151, "{tag}: stdout={stdout}\nstderr={stderr}");
    }

    // Passing a value-substituted operator to a native expecting an operator (`SelectSeq`) -> 75.
    let ho_tla = r#"---- MODULE NativeHoReject ----
EXTENDS Sequences
VARIABLE x
G(a) == a = 1
Init == x = SelectSeq(<<1, 2>>, G)
Next == UNCHANGED x
====
"#;
    let (code, stdout, stderr) =
        run_spec("reject-selectseq-val", "NativeHoReject", ho_tla, "CONSTANT G <- TRUE\nINIT Init\nNEXT Next\n", &["-tlc"]);
    assert_eq!(code, 75, "stdout={stdout}\nstderr={stderr}");
    assert!(stdout.contains("should be an operator, but instead it is: TRUE"), "stdout={stdout}");
}

#[test]
fn cfg_value_subst_scoped_sections_precedence_cycles_and_superseded() {
    // 1. Scoped replacement on a named invariant does NOT disable `INVARIANT Inv` (direct body
    //    evaluation), whereas a wrapper invariant calling `Inv` DOES observe `[M] TRUE`.
    let scoped_inv_tla = r#"---- MODULE ScopedInv ----
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
Wrap == Inv
Post == FALSE
====
"#;
    let scoped_inv_files = [("ScopedInv.tla", scoped_inv_tla)];
    assert_matrix_case(
        "scoped-inv-direct",
        "ScopedInv",
        &scoped_inv_files,
        "INIT Init\nNEXT Next\nCONSTANT Inv <- [ScopedInv] TRUE\nINVARIANT Inv\n",
        12,
        Some((2, 2, 2)),
        false,
    );
    assert_matrix_case(
        "scoped-inv-val-direct",
        "ScopedInv",
        &scoped_inv_files,
        "INIT Init\nNEXT Next\nCONSTANT Inv = [ScopedInv] TRUE\nINVARIANT Inv\n",
        12,
        Some((2, 2, 2)),
        false,
    );
    assert_matrix_case(
        "scoped-inv-wrapper",
        "ScopedInv",
        &scoped_inv_files,
        "INIT Init\nNEXT Next\nCONSTANT Inv <- [ScopedInv] TRUE\nINVARIANT Wrap\n",
        0,
        Some((3, 2, 2)),
        true,
    );
    let (code, stdout, stderr) = run_spec(
        "scoped-postcondition",
        "ScopedInv",
        scoped_inv_tla,
        "INIT Init\nNEXT Next\nCONSTANT Post <- [ScopedInv] TRUE\nPOSTCONDITION Post\n",
        &["-tlc", "-workers", "1"],
    );
    assert_eq!(code, 10, "scoped postcondition must still run original body: stdout={stdout}\nstderr={stderr}");

    // 2. Plain node binding beats module-scoped body binding on root `F` and `I!Wrap`, while
    //    direct `I!F` (separate entry node sharing M's body) observes `[M] FALSE`.
    let m_wrap = "---- MODULE M ----\nF(a) == a = 99\nWrap(a) == F(a)\n====\n";
    for (tag, call, expected_code, expected_counts) in
        [("scopes-root", "F(x)", 12, (2, 2, 2)), ("scopes-entry", "I!F(x)", 11, (1, 1, 1)), ("scopes-wrap", "I!Wrap(x)", 12, (2, 2, 2))]
    {
        let scopes_tla = format!(
            "---- MODULE Scopes ----\nEXTENDS M\nVARIABLE x\nI == INSTANCE M\nInit == x = 0\nNext == ({call}) /\\ x' = 1\nInv == x = 0\n====\n"
        );
        let files = [("M.tla", m_wrap), ("Scopes.tla", scopes_tla.as_str())];
        assert_matrix_case(
            tag,
            "Scopes",
            &files,
            "INIT Init\nNEXT Next\nCONSTANT F <- TRUE\nCONSTANT F <- [M] FALSE\nINVARIANT Inv\n",
            expected_code,
            Some(expected_counts),
            false,
        );
    }

    // 3. Self-redirect (`P <- F; F <- [M] P`) and cross-module 2-cycle (`F <- [M1] G; G <- [M2] F`)
    //    terminate in one hop without hanging.
    let cycle_tla = r#"---- MODULE Cycle ----
EXTENDS M
CONSTANT P(_)
VARIABLE x
Init == x = 0
Next == F(x) /\ x' = 1
====
"#;
    assert_matrix_case(
        "self-redirect-cycle",
        "Cycle",
        &[("M.tla", m_wrap), ("Cycle.tla", cycle_tla)],
        "INIT Init\nNEXT Next\nCONSTANT P <- F\nCONSTANT F <- [M] P\n",
        11,
        Some((1, 1, 1)),
        false,
    );
    let m1 = "---- MODULE M1 ----\nF(a) == FALSE\n====\n";
    let m2 = "---- MODULE M2 ----\nG(a) == TRUE\n====\n";
    let two_cycle_tla = r#"---- MODULE TwoCycle ----
EXTENDS M1, M2
VARIABLE x
Init == x = 0
Next == F(x) /\ x' = 1
Inv == x = 0
====
"#;
    assert_matrix_case(
        "two-cycle-single-hop",
        "TwoCycle",
        &[("M1.tla", m1), ("M2.tla", m2), ("TwoCycle.tla", two_cycle_tla)],
        "INIT Init\nNEXT Next\nCONSTANT F <- [M1] G\nCONSTANT G <- [M2] F\nINVARIANT Inv\n",
        12,
        Some((2, 2, 2)),
        false,
    );

    // 4. Superseded substitution (`F <- Bad` then `F <- TRUE`) succeeds; invalid final RHS fails.
    let probe_tla = r#"---- MODULE Probe ----
VARIABLE x
F(a) == a = 0
Init == x = 0
Next == F(x) /\ x' = 1
Bad == FALSE
====
"#;
    assert_matrix_case(
        "superseded-subst-ok",
        "Probe",
        &[("Probe.tla", probe_tla)],
        "INIT Init\nNEXT Next\nCONSTANT F <- Bad\nCONSTANT F <- TRUE\n",
        0,
        Some((3, 2, 2)),
        true,
    );
    let (code, stdout, stderr) =
        run_spec("superseded-final-bad", "Probe", probe_tla, "INIT Init\nNEXT Next\nCONSTANT F <- TRUE\nCONSTANT F <- Bad\n", &["-tlc"]);
    assert_eq!(code, 151, "final invalid RHS must still fail: stdout={stdout}\nstderr={stderr}");
    assert!(stdout.contains("different number of arguments"), "stdout={stdout}");
}

#[test]
fn cfg_value_subst_disabled_checks_startup_and_compiled_ho_fallback() {
    // 5. Disabled `TRUE` checks do not require INIT/NEXT at startup (`NoVars`, `Empty`), while
    //    real or module-scoped checks still require them.
    let novars_tla = "---- MODULE NoVars ----\nInv == FALSE\nASSUME TRUE\n====\n";
    let empty_tla = "---- MODULE Empty ----\nVARIABLE x\nInit == x \\in {}\nInv == x = 0\n====\n";
    for mode_args in [&["-tlc", "-workers", "1", "-interp"][..], &["-tlc", "-workers", "1", "-compile"][..], &["-workers", "1"][..]] {
        let (code, stdout, stderr) = run_spec("novars-true", "NoVars", novars_tla, "CONSTANT Inv <- TRUE\nINVARIANT Inv\n", mode_args);
        assert_eq!(code, 0, "NoVars {mode_args:?}: stdout={stdout}\nstderr={stderr}");

        let (code, stdout, stderr) =
            run_spec("empty-true", "Empty", empty_tla, "INIT Init\nCONSTANT Inv <- TRUE\nINVARIANT Inv\n", mode_args);
        assert_eq!(code, 0, "Empty {mode_args:?}: stdout={stdout}\nstderr={stderr}");
    }
    let (code, stdout, stderr) =
        run_spec("novars-scoped-inv", "NoVars", novars_tla, "CONSTANT Inv <- [NoVars] TRUE\nINVARIANT Inv\n", &["-tlc"]);
    assert_eq!(code, 151, "scoped invariant must still require INIT: stdout={stdout}\nstderr={stderr}");
    let (code, stdout, stderr) = run_spec("empty-real-inv", "Empty", empty_tla, "INIT Init\nINVARIANT Inv\n", &["-tlc"]);
    assert_eq!(code, 151, "real invariant must still require NEXT: stdout={stdout}\nstderr={stderr}");
    let (code, stdout, stderr) =
        run_spec("empty-scoped-inv", "Empty", empty_tla, "INIT Init\nCONSTANT Inv <- [Empty] TRUE\nINVARIANT Inv\n", &["-tlc"]);
    assert_eq!(code, 151, "scoped invariant must still require NEXT: stdout={stdout}\nstderr={stderr}");

    // 6. Compiled higher-order lowerers (`SortSeq`, `SelectSeq`, empty `FoldSeq`, `CHOOSE`
    //    injectivity) must respect `fixed_op_value` and preserve runtime errors across every tier.
    let short_sort_tla = r#"---- MODULE ShortSort ----
EXTENDS Naturals, TLC, Sequences
VARIABLE s
Lt(a, b) == a < b
Init == s \in {<<1>>, <<2, 1>>}
Next == s' = SortSeq(s, Lt)
====
"#;
    let compiled_select_tla = r#"---- MODULE CompiledSelect ----
EXTENDS Naturals, Sequences
VARIABLE s
P(a) == a > 0
Init == s = <<1, 2>>
Next == s' = SelectSeq(s, P)
====
"#;
    let empty_fold_tla = r#"---- MODULE EmptyFold ----
EXTENDS Naturals, Sequences, SequencesExt
VARIABLE x
Op(a, b) == a + b
Init == x = 0
Next == x' = FoldSeq(Op, 0, <<>>)
====
"#;
    let inject_choose_tla = r#"---- MODULE OverriddenInjective ----
EXTENDS Naturals
VARIABLE f
IsInjective(g) == \A a, b \in DOMAIN g : g[a] = g[b] => a = b
Init == f = [i \in 1..2 |-> 1]
Next == f' = CHOOSE g \in [1..2 -> 1..2] : IsInjective(g)
====
"#;
    for (tag, root, tla, cfg, expected_code, needle) in [
        ("short-sort", "ShortSort", short_sort_tla, "INIT Init\nNEXT Next\nCONSTANT Lt <- TRUE\n", 255, "SortSeq should be an operator"),
        (
            "compiled-select",
            "CompiledSelect",
            compiled_select_tla,
            "INIT Init\nNEXT Next\nCONSTANT P <- TRUE\n",
            255,
            "SelectSeq should be an operator",
        ),
        (
            "empty-fold-seq",
            "EmptyFold",
            empty_fold_tla,
            "INIT Init\nNEXT Next\nCONSTANT Op <- TRUE\n",
            255,
            "FoldSeq should be an operator",
        ),
        (
            "choose-injective-false",
            "OverriddenInjective",
            inject_choose_tla,
            "INIT Init\nNEXT Next\nCONSTANT IsInjective <- FALSE\n",
            75,
            "CHOOSE",
        ),
    ] {
        let fname = format!("{root}.tla");
        for &(mode, extra_args) in &[("tlc", &["-tlc", "-workers", "1"][..]), ("default", &["-workers", "1"][..])] {
            for &(backend, backend_args, envs, _) in VALUE_SUBST_BACKENDS {
                let mut args = extra_args.to_vec();
                args.extend_from_slice(backend_args);
                let (code, stdout, stderr) = run_spec_files(
                    tlx_testkit::tlx_default!(),
                    &format!("{tag}-{mode}-{backend}"),
                    root,
                    &[(fname.as_str(), tla)],
                    cfg,
                    &args,
                    envs,
                );
                assert_eq!(
                    code, expected_code,
                    "{tag}/{mode}/{backend}: expected {expected_code}, got {code}\nstdout={stdout}\nstderr={stderr}"
                );
                assert!(
                    stdout.contains(needle) || stderr.contains(needle),
                    "{tag}/{mode}/{backend}: expected `{needle}` in output\nstdout={stdout}\nstderr={stderr}"
                );
            }
        }
    }
}

#[test]
fn cfg_value_subst_detached_target_declines_projection() {
    // Default projection must not chase `F <- G` into `G <- [M] H` (for either definitions
    // or parameterized operator constants) or merge states that enable violations / deadlocks.
    let safe_tla = r#"---- MODULE Safe ----
EXTENDS Naturals
VARIABLES pc, history
F(a) == TRUE
G(a) == history = a
H(a) == TRUE
Init == pc = 0 /\ history = 0
Next == (UNCHANGED pc /\ history' = 1) \/ (F(1) /\ pc' = 1 /\ UNCHANGED history)
Inv == pc = 0
====
"#;
    assert_matrix_case(
        "detached-proj-safe",
        "Safe",
        &[("Safe.tla", safe_tla)],
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F <- G\nCONSTANT G <- [Safe] H\n",
        12,
        Some((4, 3, 3)),
        false,
    );

    let op_const_tla = r#"---- MODULE OpConst ----
EXTENDS Naturals
VARIABLES pc, history
CONSTANT F(_)
G(a) == history = a
H(a) == TRUE
Init == pc = 0 /\ history = 0
Next == (UNCHANGED pc /\ history' = 1) \/ (F(1) /\ pc' = 1 /\ UNCHANGED history)
Inv == pc = 0
====
"#;
    assert_matrix_case(
        "detached-proj-opconst",
        "OpConst",
        &[("OpConst.tla", op_const_tla)],
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F <- G\nCONSTANT G <- [OpConst] H\n",
        12,
        Some((4, 3, 3)),
        false,
    );

    let guard_tla = r#"---- MODULE Guard ----
EXTENDS Integers
VARIABLES x, ghost
F(a) == TRUE
G(a) == ghost = a
H(a) == TRUE
Init == x = 0 /\ ghost = 0
Next == F(0) /\ ((x' = 1 - x /\ ghost' = 0) \/ (UNCHANGED x /\ ghost' = 1))
Inv == x \in {0, 1}
====
"#;
    assert_matrix_case(
        "detached-proj-guard",
        "Guard",
        &[("Guard.tla", guard_tla)],
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F <- G\nCONSTANT G <- [Guard] H\n",
        11,
        Some((5, 4, 3)),
        false,
    );
}

#[test]
fn cfg_value_subst_detached_builtin_dispatch_preserves_original_builtin() {
    // Detached builtin dispatch preserves original builtin across all tiers (`-interp`,
    // closure, C, JIT) while direct calls still observe the scoped override:
    // - `SizeCheck`: `Size <- Len; Len <- [Sequences] Limit` (`Limit = 0`)
    // - `BothLen`: dynamic state-var sequence with both `Size(s)` (1) and `Len(s)` (0)
    // - `ConstLen`: parameterized `CONSTANT Size(_) <- Len; Len <- [Sequences] Limit`
    // - `ZeroNat`: 0-ary `MyNat <- Nat; Nat <- [Naturals] Small`
    let size_check_tla = r#"---- MODULE SizeCheck ----
EXTENDS Sequences
VARIABLE x
CONSTANT Limit
Size(a) == 0
Init == x = 0
Next == x' = Size(<<1>>)
Inv == x = 0
====
"#;
    assert_matrix_case(
        "detached-builtin-size",
        "SizeCheck",
        &[("SizeCheck.tla", size_check_tla)],
        "INIT Init\nNEXT Next\nCONSTANT Limit = 0\nCONSTANT Size <- Len\nCONSTANT Len <- [Sequences] Limit\nINVARIANT Inv\n",
        12,
        Some((2, 2, 2)),
        false,
    );

    let both_len_tla = r#"---- MODULE BothLen ----
EXTENDS Sequences, Naturals
VARIABLES x, s
CONSTANT Limit
Size(a) == 0
Init == x = 0 /\ s = <<1>>
Next == x' = Size(s) * 10 + Len(s) /\ s' = s
Inv == x = 0
====
"#;
    assert_matrix_case(
        "detached-builtin-both-len",
        "BothLen",
        &[("BothLen.tla", both_len_tla)],
        "INIT Init\nNEXT Next\nCONSTANT Limit = 0\nCONSTANT Size <- Len\nCONSTANT Len <- [Sequences] Limit\nINVARIANT Inv\n",
        12,
        Some((2, 2, 2)),
        false,
    );

    let const_len_tla = r#"---- MODULE ConstLen ----
EXTENDS Sequences
VARIABLE x
CONSTANT Limit, Size(_)
Init == x = 0
Next == x' = Size(<<1>>)
Inv == x = 0
====
"#;
    assert_matrix_case(
        "detached-builtin-const-len",
        "ConstLen",
        &[("ConstLen.tla", const_len_tla)],
        "INIT Init\nNEXT Next\nCONSTANT Limit = 0\nCONSTANT Size <- Len\nCONSTANT Len <- [Sequences] Limit\nINVARIANT Inv\n",
        12,
        Some((2, 2, 2)),
        false,
    );

    let zero_nat_tla = r#"---- MODULE ZeroNat ----
EXTENDS Naturals
VARIABLE x
Small == {0}
MyNat == {}
Init == x = 0
Next == x' = IF (1 \in MyNat) /\ ~(1 \in Nat) THEN 1 ELSE 0
Inv == x = 0
====
"#;
    assert_matrix_case(
        "detached-builtin-zero-nat",
        "ZeroNat",
        &[("ZeroNat.tla", zero_nat_tla)],
        "INIT Init\nNEXT Next\nCONSTANT MyNat <- Nat\nCONSTANT Nat <- [Naturals] Small\nINVARIANT Inv\n",
        12,
        Some((2, 2, 2)),
        false,
    );
}
