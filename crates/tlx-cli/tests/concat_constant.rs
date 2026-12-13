//! A constant operand of `\o` that the other operand's shape cannot hold
//! (`<< <<1, 2>> >> \o [p \in 1..k |-> <<p + 2>>]`: a pair before
//! 1-tuples) keeps its own representation. Lowered into the other operand's
//! shape, it was a static failure: every evaluation of the action failed and
//! fell back to the interpreter, with no layout miss to widen the shape.
//!
//! Both selected pairs are two long, so each transition adds
//! `Len(Cut(n)[1]) + Len(Tail2(n)[n + 1]) == 4` and the total after `n`
//! transitions is `(4 * n) % 7`. `Inv` checks that exact relation, which the
//! fixture's counter alone cannot express, so a fixture that silently changed
//! one contribution is reported instead of counting the same 31 states.

use std::path::Path;

/// The fixture spec, with `cut` (the first element of `Cut`'s constant
/// operand) substituted so one template serves the pair and singleton forms.
fn spec(cut: &str) -> String {
    format!(
        r#"---- MODULE ConcatMixed ----
EXTENDS Naturals, Sequences
CONSTANT N
VARIABLES n, total
Cut(k) == << {cut} >> \o [p \in 1..k |-> <<p + 2>>]
Tail2(k) == [p \in 1..k |-> <<p + 2>>] \o << <<1, 2>> >>
Init == n = 0 /\ total = 0
Next == /\ n < N
        /\ n' = n + 1
        /\ total' = (total + Len(Cut(n)[1]) + Len(Tail2(n)[n + 1])) % 7
Inv == total = (4 * n) % 7
====
"#
    )
}

const CFG: &str = "CONSTANT N = 30\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// `tlx check` in `dir` with `args` and environment `env`: exit code and
/// output (stdout and stderr).
fn run(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let out = tlx_testkit::tlx!().args(["check", "ConcatMixed.tla"]).args(args).envs(env.iter().copied()).dir(dir).run();
    (out.code, out.text())
}

use tlx_testkit::cli::counts;

#[test]
fn a_constant_operand_outside_the_other_shape_does_not_fall_back() {
    let dir = tlx_testkit::TempDir::with_spec("concat_constant", &spec("<<1, 2>>"), CFG);
    let (code, plain) = run(&dir, &[], &[]);
    assert_eq!(code, 0, "{plain}");
    assert_eq!(
        counts(&plain),
        ["31 states generated, 31 distinct states found, 0 states left on queue.", "The depth of the complete state graph search is 31."]
    );
    let modes: [&[(&str, &str)]; 3] = [
        &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")],
        &[("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")],
        &[("TLX_PARANOID", "1"), ("TLX_NATIVE_SYNC", "1")],
    ];
    for env in modes {
        let (code, out) = run(&dir, &["-compile"], env);
        assert_eq!((code, counts(&out)), (0, counts(&plain)), "{env:?}:\n{out}");
        assert!(!out.contains("fell back to the interpreter"), "{env:?}:\n{out}");
    }
}

/// The same bounded model with a one-long constant operand contributes three
/// per transition, so the strengthened `Inv` must report a violation: the
/// exact-total oracle is not vacuous.
#[test]
fn a_singleton_constant_operand_violates_the_expected_total() {
    let dir = tlx_testkit::TempDir::with_spec("concat_constant_singleton", &spec("<<1>>"), CFG);
    let (code, out) = run(&dir, &[], &[]);
    assert_eq!(code, 12, "{out}");
    assert!(out.contains("Invariant Inv is violated"), "{out}");
}
