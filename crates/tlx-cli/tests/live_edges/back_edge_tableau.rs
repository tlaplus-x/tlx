//! Regression tests for probing effectful/level-dependent tableau predicates on
//! admitted non-coarse back-edges and self-loops (`!is_new`) across `EdgeRec`
//! and `LiveProbe`.

use super::{run_precedence_matrix, run_view_sym_mode_matrix, VIEW_SYM_MODES};

fn assert_div0_not_liveness(ctx: &str, label: &str, code: i32, text: &str) {
    assert_eq!(code, 255, "{ctx} {label}: {text}");
    assert!(text.contains("The second argument of \\div is 0."), "{ctx} {label}: {text}");
    assert!(!text.contains("Temporal property Prop was violated."), "{ctx} {label}: {text}");
}

/// Effectful/level-dependent tableau predicates must be probed on admitted
/// back-edges and self-loops (`!is_new`) in both `EdgeRec` (no `VIEW`/`SYMMETRY`)
/// and `LiveProbe` (`VIEW`/`SYMMETRY`), across `-interp`, `-compile`, default,
/// `-tlc`, and `TLX_VALUE_STORE=1`, failing with division-by-zero (exit 255)
/// instead of a false liveness violation (exit 13).
#[test]
fn tableau_back_edge_level_error_reports_div0_across_shapes_and_modes() {
    // 1. 3-cycle back-edge `2 -> 0` at destination level 4, and self-loop `0 -> 0`
    //    at destination level 2 (both without VIEW and with VIEW).
    let cycle_tla = r#"---- MODULE TableauBackEdgeLevelError ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
IdView == x
Spec == Init /\ [][Next]_x
Prop == (x = 0) ~> (1 \div (4 - TLCGet("level")) = 99)
====
"#;
    let self_loop_tla = r#"---- MODULE TableauBackEdgeSelfLoop ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x
IdView == x
Spec == Init /\ [][Next]_x
Prop == (x = 0) ~> (1 \div (2 - TLCGet("level")) = 99)
====
"#;
    let base_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let view_cfg = "SPECIFICATION Spec\nVIEW IdView\nPROPERTY Prop\n";
    for (tag, module, tla) in [
        ("tab-backedge-cycle", "TableauBackEdgeLevelError", cycle_tla),
        ("tab-backedge-selfloop", "TableauBackEdgeSelfLoop", self_loop_tla),
    ] {
        run_precedence_matrix(tag, module, tla, base_cfg, &[], |label, code, text| {
            assert_div0_not_liveness(tag, label, code, text);
        });
        run_view_sym_mode_matrix(&format!("{tag}-view"), tla, view_cfg, VIEW_SYM_MODES, |label, code, text| {
            assert_div0_not_liveness(&format!("{tag}-view"), label, code, text);
        });
    }

    // 2. SYMMETRY `LiveProbe` control with a back-edge level error at level 4.
    let sym_tla = r#"---- MODULE TableauBackEdgeSym ----
EXTENDS Integers, TLC
CONSTANT S
VARIABLES x, y
Init == x = 0 /\ y \in S
Next == x' = (x + 1) % 3 /\ y' = y
Sym == Permutations(S)
Spec == Init /\ [][Next]_<<x, y>>
Prop == (x = 0) ~> (1 \div (4 - TLCGet("level")) = 99)
====
"#;
    let sym_cfg = "SPECIFICATION Spec\nCONSTANT S = {a, b}\nSYMMETRY Sym\nPROPERTY Prop\n";
    run_view_sym_mode_matrix("tab-backedge-sym", sym_tla, sym_cfg, VIEW_SYM_MODES, |label, code, text| {
        assert_div0_not_liveness("tab-backedge-sym", label, code, text);
    });

    // 3. Non-failing control: back-edge probing must not duplicate graph nodes
    //    or suppress a genuine liveness violation (exit 13).
    let safe_tla = r#"---- MODULE TableauBackEdgeLevelControl ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Prop == (x = 0) ~> (1 \div (10 - TLCGet("level")) = 99)
====
"#;
    run_precedence_matrix("tab-backedge-ctrl", "TableauBackEdgeLevelControl", safe_tla, base_cfg, &[], |label, code, text| {
        assert_eq!(code, 13, "tab-backedge-ctrl {label}: {text}");
        assert!(text.contains("Temporal property Prop was violated."), "tab-backedge-ctrl {label}: {text}");
        assert!(text.contains("3 distinct states found"), "tab-backedge-ctrl {label}: {text}");
    });
}

/// Register mutations in `Next` (`TLCSet(1, TLCGet(1) - 1)`) observed by a
/// tableau predicate (`1 \div TLCGet(1)`) on a back-edge (`2 -> 0`) must fail
/// with division by zero (exit 255) across `-interp`, `-compile`, `-tlc`,
/// default mode, and `VIEW`.
#[test]
fn tableau_back_edge_register_error_reports_div0() {
    // Guard `1 \div TLCGet(1)` with `x = 0` so source-state `end(x = 2)`
    // short-circuits and only the back-edge `found(x = 0)` can reach `1 \div 0`,
    // plus the unguarded `(x = 0) ~> (1 \div TLCGet(1) = 99)` variant.
    for (tag, module, prop) in [
        ("tab-backedge-reg-guarded", "TableauBackEdgeRegGuarded", "(x = 0) ~> (x = 0 /\\ 1 \\div TLCGet(1) = 99)"),
        ("tab-backedge-reg-plain", "TableauBackEdgeRegisterError", "(x = 0) ~> (1 \\div TLCGet(1) = 99)"),
    ] {
        let tla = format!(
            "---- MODULE {module} ----\n\
             EXTENDS Integers, TLC\n\
             VARIABLE x\n\
             Init == x = 0 /\\ TLCSet(1, 3)\n\
             Next == TLCSet(1, TLCGet(1) - 1) /\\ x' = (x + 1) % 3\n\
             IdView == x\n\
             Spec == Init /\\ [][Next]_x\n\
             Prop == {prop}\n\
             ====\n"
        );
        let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
        let view_cfg = "SPECIFICATION Spec\nVIEW IdView\nPROPERTY Prop\n";
        let dir = tlx_testkit::TempDir::with_spec(tag, &tla, cfg);
        let file = format!("{module}.tla");
        for (label, use_default, mode_args, extra_env) in [
            ("interp-tlc-1w", false, &["-interp", "-workers", "1"][..], &[][..]),
            ("compile-tlc-1w", false, &["-compile", "-workers", "1"][..], &[][..]),
            ("default-1w", true, &["-workers", "1"][..], &[][..]),
            ("compile-store-gc-1w", false, &["-compile", "-workers", "1"][..], &[("TLX_VALUE_STORE", "1")][..]),
        ] {
            let mut cmd = if use_default { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
            cmd.dir(&dir).args(["check", &file]).args(mode_args).env("TLX_PARANOID", "1").timeout(std::time::Duration::from_secs(30));
            for &(k, v) in extra_env {
                cmd.env(k, v);
            }
            let out = cmd.run();
            assert_div0_not_liveness(tag, label, out.code, &out.text());
        }
        let view_modes: &[(&str, bool, &[&str])] = &[
            ("interp-tlc-1w", false, &["-interp", "-workers", "1"]),
            ("compile-tlc-1w", false, &["-compile", "-workers", "1"]),
            ("default-1w", true, &["-workers", "1"]),
        ];
        run_view_sym_mode_matrix(&format!("{tag}-view"), &tla, view_cfg, view_modes, |label, code, text| {
            assert_div0_not_liveness(&format!("{tag}-view"), label, code, text);
        });
    }
}

/// A back-edge tableau evaluation error at level 4 must take precedence over a
/// deeper `INVARIANT` violation at depth 5 (ensuring primary BFS halts and
/// `live_atoms_ok` is never falsely `true` after a skipped back-edge).
#[test]
fn back_edge_level_error_precedes_deeper_invariant_violation() {
    let assert_div0_not_inv = |ctx: &str, label: &str, code: i32, text: &str| {
        assert_eq!(code, 255, "{ctx} {label}: {text}");
        assert!(text.contains("The second argument of \\div is 0."), "{ctx} {label}: {text}");
        assert!(!text.contains("Invariant Inv is violated."), "{ctx} {label}: {text}");
    };

    // Guard `1 \div (4 - TLCGet("level"))` with `x = 0` so the new state `x = 3`
    // at level 4 short-circuits and only the `!is_new` back-edge `2 -> 0` at
    // level 4 can trigger division by zero before `3 -> 4` violates `Inv` at depth 5.
    for (order_tag, branch) in [("backedge-first", "x' = 0 \\/ x' = 3"), ("forward-first", "x' = 3 \\/ x' = 0")] {
        let tla = format!(
            "---- MODULE BackEdgeBeforeDeepInv ----\n\
             EXTENDS Integers, TLC\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == CASE x = 0 -> x' = 1\n\
             \x20         [] x = 1 -> x' = 2\n\
             \x20         [] x = 2 -> ({branch})\n\
             \x20         [] x = 3 -> x' = 4\n\
             \x20         [] OTHER -> UNCHANGED x\n\
             Inv == x # 4\n\
             IdView == x\n\
             Spec == Init /\\ [][Next]_x\n\
             Prop == (x = 0) ~> (x = 0 /\\ 1 \\div (4 - TLCGet(\"level\")) = 99)\n\
             ====\n"
        );
        let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
        let view_cfg = "SPECIFICATION Spec\nVIEW IdView\nINVARIANT Inv\nPROPERTY Prop\n";
        run_precedence_matrix(&format!("backedge-inv-{order_tag}"), "BackEdgeBeforeDeepInv", &tla, cfg, &[], |label, code, text| {
            assert_div0_not_inv(&format!("plain-{order_tag}"), label, code, text)
        });
        run_view_sym_mode_matrix(&format!("backedge-inv-view-{order_tag}"), &tla, view_cfg, VIEW_SYM_MODES, |label, code, text| {
            assert_div0_not_inv(&format!("view-{order_tag}"), label, code, text)
        });
    }
}
