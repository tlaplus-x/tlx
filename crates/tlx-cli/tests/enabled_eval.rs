//! Regression tests for `ENABLED` evaluation semantics:
//! - Primed `ENABLED` (`(ENABLED A)'`) evaluates `A` over the target state `s1`
//!   (both complete and partial) rather than `s0`.
//! - `ENABLED` in `Init` evaluates over the partial initial state being built,
//!   succeeding when only assigned variables are read and reporting undefined
//!   variables otherwise.
//! - Nested `ENABLED` with primed `ENABLED` (`ENABLED (Inc /\ (ENABLED Inc)')`)
//!   evaluates inner primed `ENABLED` against the outer `ENABLED`'s target state.
//! - Shifted-state `ENABLED` and `\cdot` bypass stale `LetCache` and memoized
//!   by-name `Thunk` entries from the enclosing state.

use tlx_testkit::TempDir;

type Backend = (&'static str, &'static [&'static str], &'static [(&'static str, &'static str)]);

const BACKENDS: [Backend; 6] = [
    ("interp", &["-interp"], &[]),
    ("paranoid-interp", &["-interp"], &[("TLX_PARANOID", "1")]),
    ("fast-ir", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1")]),
    ("jit", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")]),
    ("cgen", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
    ("paranoid-compile", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")]),
];

struct Expect<'a> {
    code: i32,
    extra_args: &'a [&'a str],
    contains: &'a [&'a str],
}

fn check_all_backends(name: &str, files: &[(&str, &str)], cfg: &str, expect: &Expect<'_>) {
    let dir = TempDir::new(&format!("enabled_eval_{name}"));
    for (file, contents) in files {
        dir.write(file, contents);
    }
    let tla = format!("{name}.tla");
    let cfg_file = format!("{name}.cfg");
    dir.write(&cfg_file, cfg);
    for (backend, args, envs) in BACKENDS {
        let out = tlx_testkit::tlx!()
            .check(&tla)
            .cfg(&cfg_file)
            .args(["-workers", "1", "-tlc"])
            .args(expect.extra_args)
            .args(args)
            .dir(&dir)
            .envs(envs.iter().copied())
            .run();
        let text = out.text();
        assert_eq!(out.code, expect.code, "{name} ({backend}): unexpected exit code\n{text}");
        for needle in expect.contains {
            assert!(text.contains(needle), "{name} ({backend}): missing {needle:?} in output:\n{text}");
        }
    }
}

#[test]
fn primed_enabled_in_next_evaluates_over_next_state() {
    // Issue #185 case 1: (ENABLED A)' holds at x' = 1 where A == x = 1 /\ x' = 2.
    let spec_true = r#"---- MODULE PrimedEnabledTrue ----
VARIABLE x
A == x = 1 /\ x' = 2
Init == x = 0
Next == x' = 1 /\ (ENABLED A)'
Inv == x = 0
====
"#;
    check_all_backends(
        "PrimedEnabledTrue",
        &[("PrimedEnabledTrue.tla", spec_true)],
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Expect { code: 12, extra_args: &[], contains: &["Invariant Inv is violated.", "2 distinct states found"] },
    );

    // Dual false case: A holds at s0 (x = 0) but NOT at s1 (x' = 1), so transition is disallowed.
    let spec_false = r#"---- MODULE PrimedEnabledFalse ----
VARIABLE x
A == x = 0 /\ x' = 0
Init == x = 0
Next == x' = 1 /\ (ENABLED A)'
====
"#;
    check_all_backends(
        "PrimedEnabledFalse",
        &[("PrimedEnabledFalse.tla", spec_false)],
        "INIT Init\nNEXT Next\n",
        &Expect {
            code: 0,
            extra_args: &["-deadlock"],
            contains: &["Model checking completed. No error has been found.", "1 distinct states found"],
        },
    );

    // Syntactic perturbations: definition wrapper P' and operator wrapper Op(ENABLED A).
    let spec_def = r#"---- MODULE PrimedEnabledDef ----
VARIABLE x
A == x = 1 /\ x' = 2
P == ENABLED A
Init == x = 0
Next == x' = 1 /\ P'
Inv == x = 0
====
"#;
    check_all_backends(
        "PrimedEnabledDef",
        &[("PrimedEnabledDef.tla", spec_def)],
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Expect { code: 12, extra_args: &[], contains: &["Invariant Inv is violated.", "2 distinct states found"] },
    );

    let spec_op = r#"---- MODULE PrimedEnabledOp ----
VARIABLE x
A == x = 1 /\ x' = 2
Op(e) == e'
Init == x = 0
Next == x' = 1 /\ Op(ENABLED A)
Inv == x = 0
====
"#;
    check_all_backends(
        "PrimedEnabledOp",
        &[("PrimedEnabledOp.tla", spec_op)],
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Expect { code: 12, extra_args: &[], contains: &["Invariant Inv is violated.", "2 distinct states found"] },
    );
}

#[test]
fn primed_enabled_over_partial_next_state_and_action_constraint() {
    // Partial next state: x' is assigned, y' is not yet assigned; ENABLED only reads x.
    let spec_partial_ok = r#"---- MODULE PrimedEnabledPartialOk ----
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ (ENABLED (x = 1 /\ x' = 2))' /\ y' = 0
====
"#;
    check_all_backends(
        "PrimedEnabledPartialOk",
        &[("PrimedEnabledPartialOk.tla", spec_partial_ok)],
        "INIT Init\nNEXT Next\n",
        &Expect {
            code: 0,
            extra_args: &["-deadlock"],
            contains: &["Model checking completed. No error has been found.", "2 distinct states found"],
        },
    );

    // Partial next state before any assignment when body reads no unprimed variables.
    let spec_before_assign = r#"---- MODULE PrimedEnabledBeforeAssign ----
VARIABLE x
Init == x = 0
Next == (ENABLED (x' = 1))' /\ x' = 1
====
"#;
    check_all_backends(
        "PrimedEnabledBeforeAssign",
        &[("PrimedEnabledBeforeAssign.tla", spec_before_assign)],
        "INIT Init\nNEXT Next\n",
        &Expect {
            code: 0,
            extra_args: &["-deadlock"],
            contains: &["Model checking completed. No error has been found.", "2 distinct states found"],
        },
    );

    // Partial next state reading unassigned y must report undefined identifier y.
    let spec_partial_err = r#"---- MODULE PrimedEnabledPartialErr ----
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ (ENABLED (y = 0 /\ x' = 2))' /\ y' = 0
====
"#;
    check_all_backends(
        "PrimedEnabledPartialErr",
        &[("PrimedEnabledPartialErr.tla", spec_partial_err)],
        "INIT Init\nNEXT Next\n",
        &Expect { code: 75, extra_args: &["-deadlock"], contains: &["identifier y is either undefined or not an operator"] },
    );

    // UNCHANGED of unassigned y inside primed ENABLED over partial next state must error.
    let spec_partial_unchanged_err = r#"---- MODULE PrimedEnabledUnchangedErr ----
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ (ENABLED (x' = 2 /\ UNCHANGED y))' /\ y' = 0
====
"#;
    check_all_backends(
        "PrimedEnabledUnchangedErr",
        &[("PrimedEnabledUnchangedErr.tla", spec_partial_unchanged_err)],
        "INIT Init\nNEXT Next\n",
        &Expect { code: 75, extra_args: &["-deadlock"], contains: &["identifier y is either undefined or not an operator"] },
    );

    // Primed ENABLED in ACTION_CONSTRAINT and with TLCGet("level").
    let spec_ac = r#"---- MODULE PrimedEnabledAC ----
EXTENDS Integers, TLC
VARIABLE x
A == x = 1 /\ x' = 2
Init == x = 0
Next == x' \in {1, 2}
AC == (ENABLED A)' /\ (ENABLED (TLCGet("level") = 2 /\ x' = 2))'
====
"#;
    check_all_backends(
        "PrimedEnabledAC",
        &[("PrimedEnabledAC.tla", spec_ac)],
        "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\n",
        &Expect {
            code: 0,
            extra_args: &["-deadlock"],
            contains: &["Model checking completed. No error has been found.", "2 distinct states found"],
        },
    );

    // Primed ENABLED inside an INSTANCE with expression substitution.
    let sub_tla = r#"---- MODULE PrimedEnabledSub ----
EXTENDS Integers
VARIABLE a
P == ENABLED (a = 2 /\ a' = 3)
====
"#;
    let spec_inst = r#"---- MODULE PrimedEnabledInst ----
EXTENDS Integers
VARIABLE x
I == INSTANCE PrimedEnabledSub WITH a <- x + 1
Init == x = 0
Next == x' = 1 /\ (I!P)'
Inv == x = 0
====
"#;
    check_all_backends(
        "PrimedEnabledInst",
        &[("PrimedEnabledSub.tla", sub_tla), ("PrimedEnabledInst.tla", spec_inst)],
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Expect { code: 12, extra_args: &[], contains: &["Invariant Inv is violated.", "2 distinct states found"] },
    );
}

#[test]
fn enabled_in_partial_init() {
    // Issue #185 case 2: ENABLED in Init before y is assigned.
    let spec_ok = r#"---- MODULE InitEnabledPartial ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ ENABLED (x' = x + 1) /\ y = 0
Next == UNCHANGED <<x, y>>
====
"#;
    check_all_backends(
        "InitEnabledPartial",
        &[("InitEnabledPartial.tla", spec_ok)],
        "INIT Init\nNEXT Next\n",
        &Expect { code: 0, extra_args: &[], contains: &["Model checking completed. No error has been found.", "1 distinct states found"] },
    );

    // Before any variable is assigned, plus UNCHANGED / <<A>>_v / [A]_v / \cdot on assigned vars.
    let spec_ops = r#"---- MODULE InitEnabledOps ----
EXTENDS Integers
VARIABLES x, y
Init ==
    /\ ENABLED (x' = 1)
    /\ x = 0
    /\ ENABLED (x' = 0 /\ UNCHANGED x)
    /\ ENABLED <<x' = x + 1>>_x
    /\ ENABLED [FALSE]_x
    /\ ENABLED ((x' = x + 1) \cdot (x = 1 /\ x' = 2))
    /\ y = 0
Next == UNCHANGED <<x, y>>
====
"#;
    check_all_backends(
        "InitEnabledOps",
        &[("InitEnabledOps.tla", spec_ops)],
        "INIT Init\nNEXT Next\n",
        &Expect { code: 0, extra_args: &[], contains: &["Model checking completed. No error has been found.", "1 distinct states found"] },
    );

    // Reading unassigned y in Init's ENABLED errors.
    let spec_err = r#"---- MODULE InitEnabledErr ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ ENABLED (x' = y + 1) /\ y = 0
Next == UNCHANGED <<x, y>>
====
"#;
    check_all_backends(
        "InitEnabledErr",
        &[("InitEnabledErr.tla", spec_err)],
        "INIT Init\nNEXT Next\n",
        &Expect { code: 75, extra_args: &[], contains: &["identifier y is either undefined or not an operator"] },
    );

    // UNCHANGED of unassigned y in Init's ENABLED errors.
    let spec_unchanged_err = r#"---- MODULE InitEnabledUnchangedErr ----
VARIABLES x, y
Init == x = 0 /\ ENABLED (x' = 1 /\ UNCHANGED y) /\ y = 0
Next == UNCHANGED <<x, y>>
====
"#;
    check_all_backends(
        "InitEnabledUnchangedErr",
        &[("InitEnabledUnchangedErr.tla", spec_unchanged_err)],
        "INIT Init\nNEXT Next\n",
        &Expect { code: 75, extra_args: &[], contains: &["identifier y is either undefined or not an operator"] },
    );

    // Composition inside Init's ENABLED reading unassigned y errors.
    let spec_compose_err = r#"---- MODULE InitEnabledComposeErr ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ ENABLED ((x' = x + 1) \cdot (y = 0 /\ x' = 2)) /\ y = 0
Next == UNCHANGED <<x, y>>
====
"#;
    check_all_backends(
        "InitEnabledComposeErr",
        &[("InitEnabledComposeErr.tla", spec_compose_err)],
        "INIT Init\nNEXT Next\n",
        &Expect { code: 75, extra_args: &[], contains: &["identifier y is either undefined or not an operator"] },
    );
}

#[test]
fn nested_enabled_with_primed_and_unprimed_inner() {
    // Issue #185 case 3: nested ENABLED with primed ENABLED in Next and INVARIANT.
    let spec_nested = r#"---- MODULE NestedEnabledPrimed ----
EXTENDS Integers
VARIABLE x
Inc == x < 2 /\ x' = x + 1
Init == x = 0
Next == Inc /\ ENABLED (Inc /\ (ENABLED Inc)')
Inv ==
    /\ x < 2
    /\ (x = 0 => ENABLED (Inc /\ (ENABLED Inc)'))
    /\ (x = 1 => ~ENABLED (Inc /\ (ENABLED Inc)'))
====
"#;
    check_all_backends(
        "NestedEnabledPrimed",
        &[("NestedEnabledPrimed.tla", spec_nested)],
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Expect {
            code: 0,
            extra_args: &["-deadlock"],
            contains: &["Model checking completed. No error has been found.", "2 distinct states found"],
        },
    );

    // Doubly-nested primed ENABLED over a partial state.
    let spec_double = r#"---- MODULE DoublyNestedPrimed ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ (ENABLED (x' = 2 /\ (ENABLED (x = 2 /\ x' = 3))'))' /\ y' = 0
====
"#;
    check_all_backends(
        "DoublyNestedPrimed",
        &[("DoublyNestedPrimed.tla", spec_double)],
        "INIT Init\nNEXT Next\n",
        &Expect {
            code: 0,
            extra_args: &["-deadlock"],
            contains: &["Model checking completed. No error has been found.", "2 distinct states found"],
        },
    );

    // Unprimed inner ENABLED still reads outer ENABLED's s0, not s1.
    let spec_unprimed_inner = r#"---- MODULE NestedEnabledUnprimed ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 /\ ENABLED (x' = 2 /\ ENABLED (x = 0 /\ x' = 3))
====
"#;
    check_all_backends(
        "NestedEnabledUnprimed",
        &[("NestedEnabledUnprimed.tla", spec_unprimed_inner)],
        "INIT Init\nNEXT Next\n",
        &Expect {
            code: 0,
            extra_args: &["-deadlock"],
            contains: &["Model checking completed. No error has been found.", "2 distinct states found"],
        },
    );

    // Nested unprimed + primed ENABLED inside partial Init.
    let spec_init_nested = r#"---- MODULE NestedEnabledInInit ----
EXTENDS Integers
VARIABLES x, y
Init ==
    /\ x = 0
    /\ ENABLED (x' = 1 /\ ENABLED (x = 0 /\ x' = 2) /\ (ENABLED (x = 1 /\ x' = 3))')
    /\ y = 0
Next == UNCHANGED <<x, y>>
====
"#;
    check_all_backends(
        "NestedEnabledInInit",
        &[("NestedEnabledInInit.tla", spec_init_nested)],
        "INIT Init\nNEXT Next\n",
        &Expect { code: 0, extra_args: &[], contains: &["Model checking completed. No error has been found.", "1 distinct states found"] },
    );
}

#[test]
fn shifted_state_bypasses_outer_let_and_thunk_caches() {
    // LET p cached as TRUE at x = 0 must re-evaluate to FALSE at x' = 1 inside (ENABLED ...)'
    let spec_let_false = r#"---- MODULE ShiftedLetFalse ----
VARIABLE x
Init == x = 0
Next ==
    LET p == x = 0
    IN /\ p
       /\ x' = 1
       /\ (ENABLED (p /\ x' = 2))'
====
"#;
    check_all_backends(
        "ShiftedLetFalse",
        &[("ShiftedLetFalse.tla", spec_let_false)],
        "INIT Init\nNEXT Next\n",
        &Expect {
            code: 0,
            extra_args: &["-deadlock"],
            contains: &["Model checking completed. No error has been found.", "1 distinct states found"],
        },
    );

    // LET p cached as FALSE at x = 0 must re-evaluate to TRUE at x' = 1 inside (ENABLED ...)'
    let spec_let_true = r#"---- MODULE ShiftedLetTrue ----
VARIABLE x
Init == x = 0
Next ==
    LET p == x = 1
    IN /\ ~p
       /\ x' = 1
       /\ (ENABLED (p /\ x' = 2))'
====
"#;
    check_all_backends(
        "ShiftedLetTrue",
        &[("ShiftedLetTrue.tla", spec_let_true)],
        "INIT Init\nNEXT Next\n",
        &Expect {
            code: 0,
            extra_args: &["-deadlock"],
            contains: &["Model checking completed. No error has been found.", "2 distinct states found"],
        },
    );

    // Memoized by-name argument in INVARIANT must not leak s0's value into nested primed ENABLED.
    let spec_thunk = r#"---- MODULE ShiftedThunk ----
VARIABLE x
Op(a) == a /\ ENABLED (x' = 1 /\ (ENABLED (x' = 2 /\ a))')
Init == x = 0
Next == UNCHANGED x
Inv == ~Op(x = 0)
====
"#;
    check_all_backends(
        "ShiftedThunk",
        &[("ShiftedThunk.tla", spec_thunk)],
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &Expect { code: 0, extra_args: &[], contains: &["Model checking completed. No error has been found.", "1 distinct states found"] },
    );

    // LET p cached at x = 0 must re-evaluate at intermediate state x = 1 in A \cdot B.
    let spec_compose_let = r#"---- MODULE ShiftedComposeLet ----
VARIABLE x
Init == x = 0
Next ==
    LET p == x = 0
    IN p /\ ((x' = 1) \cdot (p /\ x' = 2))
====
"#;
    check_all_backends(
        "ShiftedComposeLet",
        &[("ShiftedComposeLet.tla", spec_compose_let)],
        "INIT Init\nNEXT Next\n",
        &Expect {
            code: 0,
            extra_args: &["-deadlock"],
            contains: &["Model checking completed. No error has been found.", "1 distinct states found"],
        },
    );
}

#[test]
fn default_mode_preserves_primed_and_nested_enabled_verdicts() {
    // Default mode (without `-tlc`, so automatic symmetry / normalization runs)
    // must preserve verdicts for primed ENABLED even with interchangeable model values.
    let spec = r#"---- MODULE DefaultModePrimedEnabled ----
CONSTANT P
VARIABLES owner, done
A == owner \in P /\ done' = TRUE /\ UNCHANGED owner
Init == owner = "none" /\ done = FALSE
Next ==
    \/ (\E p \in P : owner' = p /\ UNCHANGED done /\ (ENABLED A)')
    \/ (owner \in P /\ done' = TRUE /\ UNCHANGED owner)
Inv == ~done
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANTS P = {p1, p2}\nINVARIANT Inv\n";
    let dir = TempDir::with_spec("DefaultModePrimedEnabled", spec, cfg);
    for (backend, args, envs) in BACKENDS {
        let out = tlx_testkit::tlx!()
            .check("DefaultModePrimedEnabled.tla")
            .cfg("DefaultModePrimedEnabled.cfg")
            .args(["-workers", "1", "-deadlock"])
            .args(args)
            .dir(&dir)
            .envs(envs.iter().copied())
            .run();
        let text = out.text();
        assert_eq!(out.code, 12, "default mode ({backend}): expected Inv violation\n{text}");
        assert!(text.contains("Invariant Inv is violated."), "default mode ({backend}):\n{text}");
    }
}
