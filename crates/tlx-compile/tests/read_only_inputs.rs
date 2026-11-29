//! A read-only external input (`ndJsonDeserialize`, ...) is not a volatile
//! effect when the program contains no writer or external-command builtin:
//! its result is fixed for the run, so the expressions that read it can be
//! memoized. A program that writes keeps it volatile and re-reads the file.

use std::sync::Arc;

use tlx_compile::lower::Lowerer;
use tlx_compile::types::Typing;
use tlx_layout::{Layout, Shape};

/// Whether the lowered `Next` contains a volatile statement (an effect that
/// must be evaluated again on every run), for the spec with `extra`
/// definitions.
fn next_is_volatile(extra: &str) -> bool {
    let dir = tlx_testkit::TempDir::new("read_only_inputs");
    let data = dir.write("n.ndjson", "5\n7\n9\n");
    // The input's path is absolute: the spec is loaded from another
    // temporary directory.
    let spec = tlx_testkit::module(
        "ReadOnly",
        &format!(
            r#"EXTENDS Naturals, Sequences, TLC, Json
P == "{path}"
Log == ndJsonDeserialize(P)
Read(l) == ndJsonDeserialize(P)[l]
{extra}
VARIABLE x
Init == x = 0
Next == x' = Read(1) + Log[2] + Read(2 * 1)
"#,
            path = data.display()
        ),
    );
    let model = tlx_testkit::spec::load(&spec, "INIT Init\nNEXT Next\n");
    assert_eq!(model.ip.inputs_immutable(), extra.is_empty(), "the purity gate");
    let mut lw = Lowerer::with_typing(&model.ip, Typing::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 100 }]))));
    let mut volatile = false;
    let mut statements = 0;
    for a in model.actions() {
        let f = lw.lower_action(a).unwrap_or_else(|e| panic!("lower {}: {}", a.name, e.0));
        volatile |= lw.stmt_volatile(&f.body);
        statements += 1;
    }
    assert_eq!(statements, 1, "the model has one action");
    volatile
}

#[test]
fn a_pure_read_only_input_is_not_volatile() {
    assert!(!next_is_volatile(""), "a read-only input must be memoizable in a program that never writes");
}

#[test]
fn a_writer_keeps_the_read_volatile() {
    assert!(next_is_volatile("Write == JsonSerialize(P, <<1>>)"), "a read is volatile when the program writes");
}
