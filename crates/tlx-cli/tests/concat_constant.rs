//! A constant operand of `\o` that the other operand's shape cannot hold
//! (`<< <<1, 2>> >> \o [p \in 1..k |-> <<p + 2>>]`: a pair before
//! 1-tuples) keeps its own representation. Lowered into the other operand's
//! shape, it was a static failure: every evaluation of the action failed and
//! fell back to the interpreter, with no layout miss to widen the shape.

use std::path::Path;

const SPEC: &str = r#"---- MODULE ConcatMixed ----
EXTENDS Naturals, Sequences
CONSTANT N
VARIABLES n, total
Cut(k) == << <<1, 2>> >> \o [p \in 1..k |-> <<p + 2>>]
Tail2(k) == [p \in 1..k |-> <<p + 2>>] \o << <<1, 2>> >>
Init == n = 0 /\ total = 0
Next == /\ n < N
        /\ n' = n + 1
        /\ total' = (total + Len(Cut(n)[1]) + Len(Tail2(n)[n + 1])) % 7
Inv == total < 7
====
"#;

/// `tlx check` in `dir` with `args` and environment `env`: exit code and
/// output (stdout and stderr).
fn run(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let out = tlx_testkit::tlx!().args(["check", "ConcatMixed.tla"]).args(args).envs(env.iter().copied()).dir(dir).run();
    (out.code, out.text())
}

use tlx_testkit::cli::counts;

#[test]
fn a_constant_operand_outside_the_other_shape_does_not_fall_back() {
    let dir = tlx_testkit::TempDir::with_spec(
        "concat_constant",
        SPEC,
        "CONSTANT N = 30\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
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
