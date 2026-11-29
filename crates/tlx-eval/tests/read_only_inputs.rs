//! Read-only external inputs (`JsonDeserialize`, `NdJsonDeserialize`,
//! `CSVRecords`) are constant-level and read once per path when the program
//! contains no writer or external-command builtin; a program that writes
//! keeps them volatile and re-reads the mutated file.

use std::path::PathBuf;
use std::sync::Arc;

use tlx_eval::env::Env;
use tlx_eval::error::EResult;
use tlx_eval::eval::Ctx;
use tlx_eval::Interp;
use tlx_sema::hir::{DefId, Expr, ExprKind, OpRef, RootSymbol};
use tlx_sema::Program;

const NDJSON: &str = "{\"v\":7}\n{\"v\":8}\n";

/// What `ndJsonDeserialize` returns for `NDJSON`.
const TRACE: &str = "<<[v |-> 7], [v |-> 8]>>";

/// A spec that reads `d.ndjson` through a 0-ary constant (`Log`) and through
/// an operator of one argument (`Read`), plus the definitions `extra`.
struct Fixture {
    /// Owns the temporary directory holding the spec and the input file.
    _dir: tlx_testkit::TempDir,
    ip: Arc<Interp>,
    data: PathBuf,
    log: DefId,
    read: DefId,
}

fn fixture(extra: &str) -> Fixture {
    fixture_with_cfg(extra, "")
}

/// `fixture`, with the `.cfg` text `cfg` (for `Def <- Other` redirects).
fn fixture_with_cfg(extra: &str, cfg: &str) -> Fixture {
    let dir = tlx_testkit::TempDir::new("read_only_inputs");
    let data = dir.write("d.ndjson", NDJSON);
    let body = format!(
        r#"EXTENDS Json
P == "{path}"
Log == ndJsonDeserialize(P)
Read(x) == ndJsonDeserialize(x)
{extra}
"#,
        path = data.display()
    );
    let path = dir.write("M.tla", &tlx_testkit::module("M", &body));
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let lookup = |prog: &mut Program, name: &str| match prog.lookup_root(name) {
        Some(RootSymbol::Def(d)) => d,
        _ => panic!("no definition {name}"),
    };
    let log = lookup(&mut prog, "Log");
    let read = lookup(&mut prog, "Read");
    let cfg = tlx_front::cfg::parse_cfg(cfg).unwrap_or_else(|e| panic!("{e:?}"));
    let ip = Interp::new(prog, cfg).unwrap_or_else(|e| panic!("{e}"));
    Fixture { _dir: dir, ip, data, log, read }
}

fn apply(ip: &Arc<Interp>, d: DefId, args: Vec<Expr>) -> EResult<tlx_value::Value> {
    ip.eval(&Expr::new(ExprKind::Apply { op: OpRef::Def(d), args }, Default::default()), &Env::default(), &Ctx::NONE)
}

fn read(ip: &Arc<Interp>, d: DefId, path: &str) -> EResult<tlx_value::Value> {
    apply(ip, d, vec![Expr::new(ExprKind::Str(path.into()), Default::default())])
}

#[test]
fn pure_reader_program_folds_and_reads_once() {
    let f = fixture("");
    let ip = &f.ip;
    assert!(ip.inputs_immutable(), "the program only reads");
    // The 0-ary constant is evaluated once at startup, and the operator's
    // result depends only on its argument.
    assert!(ip.is_const_def(f.log), "Log is evaluated once at startup");
    assert!(ip.is_pure_def(f.log), "Log is constant-level");
    assert!(!ip.def_effectful(f.log), "Log has no effect of its own");
    assert!(ip.is_pure_def(f.read), "Read is constant-level: it only reads");
    assert!(!ip.def_effectful(f.read));

    let path = f.data.to_str().unwrap();
    assert_eq!(apply(ip, f.log, vec![]).unwrap().to_string(), TRACE);
    assert_eq!(read(ip, f.read, path).unwrap().to_string(), TRACE);

    // The input is read once: later evaluations of the same path keep the
    // value even after the bytes change or the file is gone.
    std::fs::write(&f.data, "{\"v\":99}\n").unwrap();
    assert_eq!(read(ip, f.read, path).expect("memoized read").to_string(), TRACE);
    std::fs::remove_file(&f.data).unwrap();
    assert_eq!(read(ip, f.read, path).expect("memoized read").to_string(), TRACE);
    assert_eq!(apply(ip, f.log, vec![]).expect("cached constant").to_string(), TRACE);
}

#[test]
fn writer_makes_readers_volatile_and_reread() {
    let f = fixture("Write == JsonSerialize(P, <<1>>)");
    let ip = &f.ip;
    assert!(!ip.inputs_immutable(), "the program writes P");
    // TLC evaluates a 0-ary constant-level definition once at startup even
    // when it reads a file; tlx keeps that (docs/compat.md).
    assert!(ip.is_const_def(f.log), "Log is still evaluated once at startup");
    assert!(!ip.is_pure_def(f.log), "Log is not constant-level in a writing program");
    assert!(ip.def_effectful(f.log), "Log re-reads when the program writes");
    assert!(!ip.is_pure_def(f.read), "Read is volatile: the file may change");
    assert!(ip.def_effectful(f.read));

    let path = f.data.to_str().unwrap();
    assert_eq!(read(ip, f.read, path).unwrap().to_string(), TRACE);
    // A non-constant read is not cached: the same path reads the file again
    // and sees the bytes the program wrote.
    std::fs::write(&f.data, "{\"v\":99}\n").unwrap();
    assert_eq!(read(ip, f.read, path).unwrap().to_string(), "<<[v |-> 99]>>");
    std::fs::remove_file(&f.data).unwrap();
    assert!(read(ip, f.read, path).is_err(), "a volatile read must touch the file again");
}

/// A writer that only appears in a module-level `ASSUME`: `prog.assumes` is
/// not a definition, but it can still write (`tests/specs/SJ2.tla`).
#[test]
fn a_writer_only_in_an_assume_is_detected() {
    let f = fixture("ASSUME JsonSerialize(P, <<1>>)");
    assert!(!f.ip.inputs_immutable(), "an ASSUME that writes is still a write");
    assert!(!f.ip.is_pure_def(f.read), "Read is volatile when an ASSUME writes");
}

/// A `.cfg` that redirects a user operator to a writer
/// (`CONSTANTS Write <- JsonSerialize`).
#[test]
fn a_cfg_redirected_writer_is_detected() {
    let f = fixture_with_cfg("Write(p, v) == TRUE\nStep(v) == Write(P, v)", "CONSTANTS Write <- JsonSerialize\n");
    assert!(!f.ip.inputs_immutable(), "a redirected writer is still a write");
    assert!(!f.ip.is_pure_def(f.read), "Read is volatile when a redirected operator writes");
}
