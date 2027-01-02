//! Binding the `.cfg` file to a resolved program: CONSTANT values,
//! `Def = value` / `Def <- Other` overrides, and TLC's interning order.

use std::collections::HashMap;

use tlx_front::ast::FileId;
use tlx_front::cfg::{CfgValue, Config, ConstBinding};
use tlx_sema::hir::*;
use tlx_sema::{CfgRhs, Program};
use tlx_value::{Sym, Value};

use super::ConstVal;
use crate::error::{ConfigErrorKind, EResult, EvalError};

/// Convert a cfg literal to a value.
pub fn cfg_value(v: &CfgValue) -> EResult<Value> {
    Ok(match v {
        CfgValue::Int(i) => Value::Int(*i),
        CfgValue::Str(s) => Value::Str(Sym::new(s)),
        CfgValue::Bool(b) => Value::Bool(*b),
        CfgValue::ModelValue(m) => Value::ModelValue(Sym::new(m)),
        CfgValue::Set(es) => {
            // TLC builds configuration sets in a growing `ValueVec`, so
            // `-maxSetSize` applies to the raw cfg entries before deduplication
            // (unlike TLA+ source set literals, which preallocate their length).
            let limit = |e: tlx_value::ValueError| EvalError::from(e).with_config(ConfigErrorKind::ConfigLimit);
            tlx_value::limits::check_set_size(es.len()).map_err(limit)?;
            Value::set_from(es.iter().map(cfg_value).collect::<EResult<_>>()?).map_err(limit)?
        }
        CfgValue::Tuple(es) => Value::tuple(es.iter().map(cfg_value).collect::<EResult<_>>()?),
    })
}

/// All definition names a cfg refers to.
pub fn cfg_names(cfg: &Config) -> Vec<String> {
    let singles = [&cfg.init, &cfg.next, &cfg.specification];
    let lists = [&cfg.invariants, &cfg.properties, &cfg.constraints, &cfg.action_constraints];
    let tail = [&cfg.symmetry, &cfg.view, &cfg.alias];
    let names = singles.into_iter().flatten().chain(lists.into_iter().flatten()).chain(tail.into_iter().flatten());
    names.chain(&cfg.postconditions).chain(&cfg.possible).cloned().collect()
}

/// Intern the model values and strings of the cfg in order of appearance,
/// as TLC does before parsing the spec (tlc-semantics.md §1.3).
pub(super) fn intern_cfg(cfg: &Config) {
    fn walk(v: &CfgValue) {
        match v {
            CfgValue::Str(s) | CfgValue::ModelValue(s) => {
                Sym::new(s);
            }
            CfgValue::Set(es) | CfgValue::Tuple(es) => es.iter().for_each(walk),
            _ => {}
        }
    }
    for b in &cfg.constants {
        match b {
            ConstBinding::Value { value, .. } => walk(value),
            ConstBinding::OpValue { args, value, .. } => args.iter().chain([value]).for_each(walk),
            ConstBinding::Subst { .. } => {}
        }
    }
}

/// Intern source tokens in parse order, then string literals in dependency
/// order (standard modules first, root last), approximating TLC. Synthetic CLI
/// `-inv` / `-invlevel` overlay modules (and any modules loaded solely by
/// them) are interned strictly after all user modules so they never perturb
/// the intern order of the user's `.cfg` and `.tla` tokens.
pub(super) fn intern_sources(prog: &mut Program) {
    let (parse, semantic) = prog.sany_file_orders();
    let texts: Vec<_> = prog.files.iter().map(|f| f.token_texts()).collect();
    // Files loaded otherwise (not reached from the root) come last; CLI
    // overlay files come strictly after all user tokens and string literals.
    let user_rest = |order: &[FileId]| {
        (0..texts.len() as u32).map(FileId).filter(|f| !order.contains(f) && !prog.is_cli_overlay_file(*f)).collect::<Vec<_>>()
    };
    let overlay_rest = |order: &[FileId]| {
        (0..texts.len() as u32).map(FileId).filter(|f| !order.contains(f) && prog.is_cli_overlay_file(*f)).collect::<Vec<_>>()
    };
    for f in parse.iter().chain(&user_rest(&parse)) {
        for t in &texts[f.0 as usize].0 {
            Sym::new(t);
        }
    }
    for f in semantic.iter().chain(&user_rest(&semantic)) {
        for t in &texts[f.0 as usize].1 {
            Sym::new(t);
        }
    }
    for f in overlay_rest(&parse) {
        for t in &texts[f.0 as usize].0 {
            Sym::new(t);
        }
    }
    for f in overlay_rest(&semantic) {
        for t in &texts[f.0 as usize].1 {
            Sym::new(t);
        }
    }
}

/// What the cfg binds: CONSTANT values and definition overrides.
pub(super) struct CfgBindings {
    pub consts: Vec<Option<ConstVal>>,
    /// `Def = value`.
    pub def_value: HashMap<DefId, Value>,
    /// `Def <- Other`.
    pub def_redirect: HashMap<DefId, DefId>,
}

/// Resolve the CONSTANT section of `cfg` against `prog`.
pub(super) fn bind_cfg(prog: &mut Program, cfg: &Config) -> EResult<CfgBindings> {
    let mut out = CfgBindings { consts: vec![None; prog.consts.len()], def_value: HashMap::new(), def_redirect: HashMap::new() };
    // Resolve everything the cfg refers to first: definitions inside module
    // instances only exist once resolved, and module-scoped overrides
    // (`F <- [M] G`) must find them.
    for n in cfg_names(cfg) {
        prog.lookup_root(&n);
    }
    // Values first: `C <- D` may name a constant D assigned a value.
    for b in &cfg.constants {
        match b {
            ConstBinding::Value { name, value, module } => bind_value(prog, &mut out, name, cfg_value(value)?, module.as_deref()),
            ConstBinding::OpValue { name, args, value } => bind_op_value(prog, &mut out, name, args, value)?,
            ConstBinding::Subst { .. } => {}
        }
    }
    for b in &cfg.constants {
        let ConstBinding::Subst { name, op, module } = b else { continue };
        match (prog.cfg_rhs(cfg, op), module.as_deref()) {
            (Some(CfgRhs::Const { id: c, .. }), None) => {
                // `C <- D` for a constant D: C takes D's binding.
                match out.consts[c.idx()].clone() {
                    Some(ConstVal::Value(v)) => bind_value(prog, &mut out, name, v, None),
                    Some(ConstVal::Def(t) | ConstVal::Op(OpRef::Def(t))) => bind_subst(prog, &mut out, name, t, None)?,
                    _ => return Err(EvalError::new(format!("cfg: the constant `{op}` substituted for `{name}` has no value"))),
                }
            }
            (Some(CfgRhs::Def(target)), module) => bind_subst(prog, &mut out, name, target, module)?,
            (Some(CfgRhs::Const { .. }), Some(_)) | (None, _) => {
                return Err(EvalError::new(format!("cfg: `{op}` is not a definition of the spec")));
            }
        }
    }
    bind_entries(prog, &mut out);
    Ok(out)
}

/// The entry definitions (`I!Op`, imports of an anonymous INSTANCE; see
/// `Program::entry_def`) that no override binds: an alias of the definition
/// they stand for if that is not overridden either, else (it is a different
/// node, docs/compat.md D-23) its original body.
fn bind_entries(prog: &mut Program, out: &mut CfgBindings) {
    let bound = |out: &CfgBindings, d: &DefId| out.def_value.contains_key(d) || out.def_redirect.contains_key(d);
    let entries: Vec<(DefId, DefId)> = prog.entry_defs().into_iter().filter(|(e, _)| !bound(out, e)).collect();
    let (alias, own): (Vec<_>, Vec<_>) = entries.into_iter().partition(|(_, d)| !bound(out, d));
    for (e, _) in own {
        prog.require(e);
    }
    for (e, d) in alias {
        out.def_redirect.insert(e, d);
    }
}

/// `name = v` or `name = [M] v`.
///
/// TLC (`SpecProcessor.processConfig`) looks the name up among the constants
/// and definitions of the root module (and its EXTENDS closure) and assigns
/// only what it finds there; an assignment that names something else — an
/// undeclared name, a variable, a definition that only exists inside an
/// INSTANCEd module, or a module-scoped form naming an unknown module or a
/// name that module does not define — is silently ignored.
fn bind_value(prog: &mut Program, out: &mut CfgBindings, name: &str, v: Value, module: Option<&str>) {
    match (module, prog.lookup_root(name)) {
        (None, Some(RootSymbol::Const(c))) => out.consts[c.idx()] = Some(ConstVal::Value(v)),
        (None, Some(RootSymbol::Def(d))) => {
            for d in prog.def_copies(d) {
                out.def_value.insert(d, v.clone());
            }
        }
        (None, _) => {}
        // `c = [M] v`: the definitions of that name in module M.
        (Some(m), _) => {
            let ds = prog.lookup_in_module(m, name);
            for d in prog.with_entries(ds) {
                out.def_value.insert(d, v.clone());
            }
        }
    }
}

/// `F(a1, ..., an) = v`: one entry of operator constant F's table (TLC's
/// SpecProcessor.makeConstantTable: all entries take the same number of
/// arguments). Other names are ignored, as by `bind_value`.
fn bind_op_value(prog: &mut Program, out: &mut CfgBindings, name: &str, args: &[CfgValue], v: &CfgValue) -> EResult<()> {
    let Some(RootSymbol::Const(c)) = prog.lookup_root(name) else { return Ok(()) };
    let args = args.iter().map(cfg_value).collect::<EResult<Vec<_>>>()?;
    let v = cfg_value(v)?;
    match &mut out.consts[c.idx()] {
        Some(ConstVal::Table(rows)) => {
            if rows.first().is_some_and(|(a, _)| a.len() != args.len()) {
                return Err(EvalError::new(format!(
                    "The operator {name} is given different numbers of arguments in the configuration file."
                )));
            }
            std::sync::Arc::make_mut(rows).push((args, v));
        }
        slot => *slot = Some(ConstVal::Table(std::sync::Arc::new(vec![(args, v)]))),
    }
    Ok(())
}

/// `name <- target` or `name <- [M] target`.
fn bind_subst(prog: &mut Program, out: &mut CfgBindings, name: &str, target: DefId, module: Option<&str>) -> EResult<()> {
    if let Some(m) = module {
        // `F <- [M] G`: override F as defined in module M (all instances,
        // also `I!F`: TLC overrides the body, which those nodes share).
        let ds = prog.lookup_in_module(m, name);
        if ds.is_empty() {
            return Err(EvalError::new(format!("cfg: module {m} has no definition `{name}`")));
        }
        for d in prog.with_entries(ds) {
            out.def_redirect.insert(d, target);
        }
        return Ok(());
    }
    match prog.lookup_root(name) {
        Some(RootSymbol::Const(c)) => {
            let cv = if prog.consts[c.idx()].arity == 0 { ConstVal::Def(target) } else { ConstVal::Op(OpRef::Def(target)) };
            out.consts[c.idx()] = Some(cv);
        }
        Some(RootSymbol::Def(d)) => {
            // Also inside every instance of the defining module (TLC
            // overrides the OpDefNode their bodies share), but not `I!F`
            // (docs/compat.md D-23).
            for d in prog.def_copies(d) {
                out.def_redirect.insert(d, target);
            }
        }
        _ => {
            let ds = prog.defs_named(name);
            if ds.is_empty() {
                return Err(EvalError::new(format!("cfg: unknown constant `{name}`")));
            }
            for d in ds {
                out.def_redirect.insert(d, target);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_front::cfg::parse_cfg;

    fn load_files(tag: &str, root_name: &str, files: &[(&str, &str)]) -> (tlx_testkit::TempDir, Program) {
        let dir = tlx_testkit::TempDir::new(tag);
        for (name, src) in files {
            dir.write(name, src);
        }
        let prog = Program::load(&dir.join(root_name), &[]).unwrap();
        (dir, prog)
    }

    #[test]
    fn bind_cfg_preserves_direct_const_aliases_values_and_errors() {
        let sub = r#"---- MODULE SubMod ----
SubOp == 1
====
"#;
        let root = r#"---- MODULE DirectCfg ----
EXTENDS Naturals, SubMod
CONSTANT C, D, F(_, _), G(_, _)
VARIABLE x
S == INSTANCE SubMod
NullOp == 10
BinOp(a, b) == a + b
Init == x = S!SubOp
Next == UNCHANGED x
====
"#;
        let files = [("SubMod.tla", sub), ("DirectCfg.tla", root)];

        // Duplicate plain assignment + plain constant RHS alias (`C <- D`) + def redirect (`SubOp <- D`).
        let (_dir, mut prog) = load_files("eval-cfg-plain-val", "DirectCfg.tla", &files);
        let cfg = parse_cfg("CONSTANT D = 1\nCONSTANT D = 7\nCONSTANT C <- D\nCONSTANT SubOp <- D\n").unwrap();
        let bound = bind_cfg(&mut prog, &cfg).expect("plain assigned constant RHS");
        let c_id = match prog.lookup_root("C") {
            Some(RootSymbol::Const(c)) => c,
            other => panic!("expected C const, got {other:?}"),
        };
        let sub_id = match prog.lookup_root("SubOp") {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected SubOp def, got {other:?}"),
        };
        assert!(matches!(&bound.consts[c_id.idx()], Some(ConstVal::Value(Value::Int(7)))));
        assert_eq!(bound.def_value.get(&sub_id), Some(&Value::Int(7)));

        // Direct binding of ConstVal::Def and ConstVal::Op aliases without validator pre-rejection
        // (`D` and `G` have `assigned: false` in CfgRhs, but concrete bindings in `out.consts`).
        let (_dir, mut prog) = load_files("eval-cfg-direct-alias", "DirectCfg.tla", &files);
        let cfg = parse_cfg("CONSTANT D <- NullOp\nCONSTANT C <- D\nCONSTANT G <- BinOp\nCONSTANT F <- G\n").unwrap();
        let bound = bind_cfg(&mut prog, &cfg).expect("direct ConstVal alias binding");
        let c_id = match prog.lookup_root("C") {
            Some(RootSymbol::Const(c)) => c,
            other => panic!("expected C const, got {other:?}"),
        };
        let f_id = match prog.lookup_root("F") {
            Some(RootSymbol::Const(c)) => c,
            other => panic!("expected F const, got {other:?}"),
        };
        let null_id = match prog.lookup_root("NullOp") {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected NullOp def, got {other:?}"),
        };
        let bin_id = match prog.lookup_root("BinOp") {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected BinOp def, got {other:?}"),
        };
        assert!(matches!(bound.consts[c_id.idx()], Some(ConstVal::Def(d)) if d == null_id));
        assert!(matches!(bound.consts[f_id.idx()], Some(ConstVal::Op(OpRef::Def(d))) if d == bin_id));

        // Unassigned constant RHS and OpValue-overwritten constant RHS preserve concrete out.consts error.
        for cfg_src in ["CONSTANT C <- D\n", "CONSTANT D = 1\nCONSTANT D(1) = 2\nCONSTANT C <- D\n"] {
            let (_dir, mut prog) = load_files("eval-cfg-no-val", "DirectCfg.tla", &files);
            let cfg = parse_cfg(cfg_src).unwrap();
            let err = bind_cfg(&mut prog, &cfg).err().expect("expected error");
            assert_eq!(err.message, "cfg: the constant `D` substituted for `C` has no value");
        }

        // Scoped substitution targeting a constant (even when assigned) or an unknown/variable RHS
        // preserves the existing lookup error.
        for (cfg_src, rhs) in [
            ("CONSTANT D = 1\nCONSTANT SubOp <- [SubMod] D\n", "D"),
            ("CONSTANT C <- Missing\n", "Missing"),
            ("CONSTANT SubOp <- [SubMod] Missing\n", "Missing"),
            ("CONSTANT C <- x\n", "x"),
        ] {
            let (_dir, mut prog) = load_files("eval-cfg-not-def", "DirectCfg.tla", &files);
            let cfg = parse_cfg(cfg_src).unwrap();
            let err = bind_cfg(&mut prog, &cfg).err().expect("expected error");
            assert_eq!(err.message, format!("cfg: `{rhs}` is not a definition of the spec"), "cfg: {cfg_src}");
        }
    }

    #[test]
    fn bind_cfg_preserves_d23_instance_entries_and_qualified_overrides() {
        let sub = r#"---- MODULE SubMod ----
Val == 1
Wrap == Val
====
"#;
        let root = r#"---- MODULE D23Cfg ----
EXTENDS Naturals, SubMod
VARIABLE x
S == INSTANCE SubMod
Two == 2
Direct == S!Val
Indirect == S!Wrap
Init == x = Direct + Indirect
Next == UNCHANGED x
====
"#;
        let files = [("SubMod.tla", sub), ("D23Cfg.tla", root)];

        let eval_def = |cfg_src: &str, def_name: &str| -> Value {
            let (_dir, mut prog) = load_files("eval-cfg-d23", "D23Cfg.tla", &files);
            let target = match prog.lookup_root(def_name) {
                Some(RootSymbol::Def(d)) => d,
                other => panic!("expected def {def_name}, got {other:?}"),
            };
            let cfg = parse_cfg(cfg_src).unwrap();
            let ip = crate::interp::Interp::new(prog, cfg).unwrap();
            ip.eval_def_in_state(target, &[]).unwrap()
        };

        // Plain `Val <- Two`: `S!Val` keeps its own original body (D-23), while `S!Wrap` sees Two.
        let plain = "CONSTANT Val <- Two\nINIT Init\nNEXT Next\n";
        assert_eq!(eval_def(plain, "Direct"), Value::Int(1));
        assert_eq!(eval_def(plain, "Indirect"), Value::Int(2));

        // Module-scoped `Val <- [SubMod] Two`: overrides both `Val` and `S!Val`.
        let scoped = "CONSTANT Val <- [SubMod] Two\nINIT Init\nNEXT Next\n";
        assert_eq!(eval_def(scoped, "Direct"), Value::Int(2));
        assert_eq!(eval_def(scoped, "Indirect"), Value::Int(2));
    }
}
