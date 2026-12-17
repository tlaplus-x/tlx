//! Nested LET chains must not cause exponential analysis before checking starts.

use std::time::Duration;

use crate::common::BACKENDS_WITH_PARANOID;
use tlx_testkit::TempDir;

#[test]
fn shared_let_chains_finish_in_default_and_compatibility_modes() {
    // Quint emits chains of LET values referenced several times by the next
    // definition. Equality conditions additionally exercise totality inference's
    // mutually recursive branch refinement in default-mode reduction discovery.
    for (name, condition, clamp, expected) in [
        ("LetClampChain", "> 5", true, "3 states generated, 2 distinct states found"),
        ("LetEqualChain", "= 5", false, "4 states generated, 3 distinct states found"),
    ] {
        let mut spec = format!("---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext ==\n  LET a0 == x IN\n");
        for i in 1..=12 {
            let prev = format!("a{}", i - 1);
            let value = if clamp { &prev } else { "0" };
            spec += &format!("  LET a{i} == IF {prev} {condition} THEN {value} ELSE {prev} + 1 IN\n");
        }
        spec += "  x' = (a12 + 1) % 3\nInv == x \\in 0..2\n====\n";
        let dir = TempDir::with_spec(name, &spec, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
        for (mode, flags) in [("default", &[][..]), ("compatibility", &["-tlc"][..])] {
            for (backend, args, env) in BACKENDS_WITH_PARANOID {
                // `tlx!()` would inject `-tlc` even into the default-mode case.
                let out = tlx_testkit::tlx_default!()
                    .check(format!("{name}.tla"))
                    .cfg(format!("{name}.cfg"))
                    .dir(&dir)
                    .args(["-workers", "1"])
                    .args(flags)
                    .args(args)
                    .envs(env.iter().copied())
                    .timeout(Duration::from_secs(30))
                    .run();
                let text = out.text();
                assert_eq!(out.code, 0, "{name} ({mode}, {backend}):\n{text}");
                assert!(text.contains(expected), "{name} ({mode}, {backend}): missing {expected:?}\n{text}");
            }
        }
    }
}
