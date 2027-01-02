//! Binding the `.cfg` file to a resolved program: CONSTANT values,
//! `Def = value` / `Def <- Other` overrides, and TLC's interning order.

use std::collections::{HashMap, HashSet};

use tlx_front::ast::FileId;
use tlx_front::cfg::{CfgValue, Config, ConstBinding};
use tlx_sema::hir::*;
use tlx_sema::{CfgPredefined, CfgRhs, Program};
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
    cfg.section_names().map(str::to_owned).collect()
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
    /// `Def = value` / `Def <- TRUE` / `Def <- Const` / `Def <- [M] value`.
    pub def_value: HashMap<DefId, Value>,
    /// `Def <- Other` / `Def <- [M] Other` / un-overridden instance-entry
    /// aliases. Guaranteed acyclic, single-hop, and disjoint from keys of
    /// `def_value` and `def_redirect`.
    pub def_redirect: HashMap<DefId, DefId>,
    /// Un-overridden original-body clone for each definition carrying only a
    /// module-scoped override (`= [M]` or `<- [M]`), so top-level `.cfg`
    /// sections evaluate the original body directly while calls inside
    /// expressions still see the scoped override (matching TLC's `SpecProcessor`).
    pub section_orig: HashMap<DefId, DefId>,
}

/// Materialize one of TLC's predefined `defns` values (`TRUE`, `FALSE`,
/// `BOOLEAN`), matching `builtins.rs` canonical set construction.
fn predefined_value(p: CfgPredefined) -> EResult<Value> {
    Ok(match p {
        CfgPredefined::True => Value::TRUE,
        CfgPredefined::False => Value::FALSE,
        CfgPredefined::Boolean => Value::set_from(vec![Value::FALSE, Value::TRUE])?,
    })
}

/// Concrete target resolved for a `<-` substitution.
#[derive(Clone)]
enum SubstTarget {
    Def(DefId),
    Value(Value),
}

/// Resolve the CONSTANT section of `cfg` against `prog`.
pub(super) fn bind_cfg(prog: &mut Program, cfg: &Config) -> EResult<CfgBindings> {
    let mut out = CfgBindings {
        consts: vec![None; prog.consts.len()],
        def_value: HashMap::new(),
        def_redirect: HashMap::new(),
        section_orig: HashMap::new(),
    };
    let mut plain_bound: HashSet<DefId> = HashSet::new();
    let mut scoped_bound: HashSet<DefId> = HashSet::new();
    // Resolve everything the cfg refers to first: definitions inside module
    // instances only exist once resolved, and module-scoped overrides
    // (`F <- [M] G`) must find them.
    for n in cfg.section_names() {
        prog.lookup_root(n);
    }
    // Pass 1: plain `=` values and operator tables (`module: None`).
    // Plain bindings populate TLC's `defns` and node-level `toolObject`s
    // before substitutions run.
    for b in &cfg.constants {
        match b {
            ConstBinding::Value { name, value, module: None } => {
                bind_plain_value(prog, &mut out, &mut plain_bound, name, cfg_value(value)?);
            }
            ConstBinding::OpValue { name, args, value } => bind_op_value(prog, &mut out, name, args, value)?,
            ConstBinding::Value { module: Some(_), .. } | ConstBinding::Subst { .. } => {}
        }
    }
    // Pass 2: effective plain `<-` substitutions (last wins per LHS, matching
    // `check_cfg_substitutions` and TLC's `ModelConfig.overrides`).
    for (name, op) in cfg.effective_plain_substs() {
        let target = resolve_subst_target(prog, cfg, &out.consts, &out.def_value, &out.def_redirect, name, op)?;
        bind_plain_subst(prog, &mut out, &mut plain_bound, name, target)?;
    }
    // Snapshot TLC's root `defns` after plain overrides: module-scoped RHS
    // lookups read only plain bindings, never earlier module-scoped overrides.
    let plain_def_value = out.def_value.clone();
    let plain_def_redirect = out.def_redirect.clone();
    // Pass 3: module-scoped `= [M]` values (body-level overrides; plain node
    // bindings take precedence on any already-bound DefId).
    for b in &cfg.constants {
        let ConstBinding::Value { name, value, module: Some(m) } = b else { continue };
        let v = cfg_value(value)?;
        let ds = prog.lookup_in_module(m, name);
        for d in prog.with_entries(ds) {
            if !plain_bound.contains(&d) {
                out.def_value.insert(d, v.clone());
                scoped_bound.insert(d);
            }
        }
    }
    // Pass 4: effective module-scoped `<- [M]` substitutions (last wins per
    // `(module, LHS)`). Plain node bindings keep precedence over body bindings.
    for (m, name, op) in cfg.effective_mod_substs() {
        let target = resolve_subst_target(prog, cfg, &out.consts, &plain_def_value, &plain_def_redirect, name, op)?;
        let ds = prog.lookup_in_module(m, name);
        if ds.is_empty() {
            return Err(EvalError::new(format!("cfg: module {m} has no definition `{name}`")));
        }
        for d in prog.with_entries(ds) {
            if !plain_bound.contains(&d) {
                scoped_bound.insert(d);
                apply_def_target(&mut out, d, &target);
            }
        }
    }
    // Pass 5: D-23 instance entries that no override bound.
    bind_entries(prog, &mut out);
    // Pass 6: detach conflicted single-hop targets and top-level scoped
    // sections so `def_redirect` is acyclic, single-hop, and idempotent.
    detach_single_hop_and_sections(prog, &mut out, &scoped_bound);
    Ok(out)
}

/// Apply `target` to `d`, keeping `def_value` and `def_redirect` mutually
/// exclusive and omitting identity self-redirections (`d -> d`).
fn apply_def_target(out: &mut CfgBindings, d: DefId, target: &SubstTarget) {
    match target {
        SubstTarget::Def(t) => {
            out.def_value.remove(&d);
            if *t == d {
                out.def_redirect.remove(&d);
            } else {
                out.def_redirect.insert(d, *t);
            }
        }
        SubstTarget::Value(v) => {
            out.def_redirect.remove(&d);
            out.def_value.insert(d, v.clone());
        }
    }
}

/// Resolve a `<-` substitution right-hand side via `Program::cfg_rhs` and the
/// plain bindings (`consts`, `def_value`, `def_redirect`) representing TLC's
/// `defns`.
fn resolve_subst_target(
    prog: &mut Program,
    cfg: &Config,
    consts: &[Option<ConstVal>],
    def_value: &HashMap<DefId, Value>,
    def_redirect: &HashMap<DefId, DefId>,
    name: &str,
    op: &str,
) -> EResult<SubstTarget> {
    match prog.cfg_rhs(cfg, op) {
        Some(CfgRhs::Predefined(p)) => Ok(SubstTarget::Value(predefined_value(p)?)),
        Some(CfgRhs::Const { id: c, .. }) => match consts[c.idx()].clone() {
            Some(ConstVal::Value(v)) => Ok(SubstTarget::Value(v)),
            Some(ConstVal::Def(t) | ConstVal::Op(OpRef::Def(t))) => Ok(SubstTarget::Def(t)),
            _ => Err(EvalError::new(format!("cfg: the constant `{op}` substituted for `{name}` has no value"))),
        },
        Some(CfgRhs::DefValue(d) | CfgRhs::Def(d)) => {
            if let Some(v) = def_value.get(&d) {
                Ok(SubstTarget::Value(v.clone()))
            } else if let Some(&t) = def_redirect.get(&d) {
                Ok(SubstTarget::Def(t))
            } else {
                Ok(SubstTarget::Def(d))
            }
        }
        None => Err(EvalError::new(format!("cfg: `{op}` is not a definition of the spec"))),
    }
}

/// The entry definitions (`I!Op`, imports of an anonymous INSTANCE; see
/// `Program::entry_def`) that no override binds: an alias of the definition
/// they stand for if that is not overridden either, else (it is a different
/// node, docs/compat.md D-23) its original body. Nested un-overridden entry
/// chains are collapsed so every alias in `def_redirect` is single-hop.
fn bind_entries(prog: &mut Program, out: &mut CfgBindings) {
    let bound = |out: &CfgBindings, d: &DefId| out.def_value.contains_key(d) || out.def_redirect.contains_key(d);
    let entries: Vec<(DefId, DefId)> = prog.entry_defs().into_iter().filter(|(e, _)| !bound(out, e)).collect();
    let entry_map: HashMap<DefId, DefId> = entries.iter().copied().collect();
    let (alias, own): (Vec<_>, Vec<_>) = entries.into_iter().partition(|(_, d)| !bound(out, d));
    for (e, _) in own {
        prog.require(e);
    }
    for (e, mut d) in alias {
        let mut steps = 0;
        while let Some(&next) = entry_map.get(&d) {
            if bound(out, &next) || steps > entry_map.len() {
                break;
            }
            d = next;
            steps += 1;
        }
        if e != d {
            out.def_redirect.insert(e, d);
        }
    }
}

/// Enforce TLC's single-hop override semantics and direct top-level section
/// evaluation:
///
/// 1. When a substitution target `t` (in `def_redirect` or `consts`) itself
///    carries a module-scoped override (`def_value` or `def_redirect`), point
///    the substitution at a fresh un-overridden clone of `t` so calling the
///    substituted operator evaluates `t`'s original body in one step and
///    `def_redirect` is guaranteed acyclic and idempotent (preventing cycles
///    like `F <- [M1] G; G <- [M2] F` or `P <- G; Q <- F; F <- [M] P; G <- [M] Q`).
/// 2. Record an un-overridden original-body clone in `section_orig` for every
///    definition carrying only a module-scoped override so top-level `.cfg`
///    sections evaluate the section's own body directly (matching TLC's
///    `SpecProcessor`).
fn detach_single_hop_and_sections(prog: &mut Program, out: &mut CfgBindings, scoped_bound: &HashSet<DefId>) {
    let mut orig_clones: HashMap<DefId, DefId> = HashMap::new();
    let mut clone_of = |prog: &mut Program, d: DefId| -> DefId { *orig_clones.entry(d).or_insert_with(|| prog.clone_original_def(d)) };

    let mut conflicted_redirs: Vec<(DefId, DefId)> = out
        .def_redirect
        .iter()
        .filter(|&(_, &t)| out.def_value.contains_key(&t) || out.def_redirect.contains_key(&t))
        .map(|(&k, &t)| (k, t))
        .collect();
    conflicted_redirs.sort();
    for (k, t) in conflicted_redirs {
        let orig = clone_of(prog, t);
        out.def_redirect.insert(k, orig);
    }

    for slot in &mut out.consts {
        match slot {
            Some(ConstVal::Def(t)) if out.def_value.contains_key(t) || out.def_redirect.contains_key(t) => *t = clone_of(prog, *t),
            Some(ConstVal::Op(OpRef::Def(t))) if out.def_value.contains_key(t) || out.def_redirect.contains_key(t) => {
                *t = clone_of(prog, *t);
            }
            _ => {}
        }
    }

    let mut scoped_sorted: Vec<DefId> =
        scoped_bound.iter().copied().filter(|d| out.def_value.contains_key(d) || out.def_redirect.contains_key(d)).collect();
    scoped_sorted.sort();
    for d in scoped_sorted {
        let orig = clone_of(prog, d);
        out.section_orig.insert(d, orig);
    }

    debug_assert!(
        out.def_redirect.values().all(|t| !out.def_value.contains_key(t) && !out.def_redirect.contains_key(t)),
        "def_redirect targets must be acyclic, single-hop, and un-overridden"
    );
    debug_assert!(
        out.consts.iter().all(|c| match c {
            Some(ConstVal::Def(t) | ConstVal::Op(OpRef::Def(t))) => {
                !out.def_value.contains_key(t) && !out.def_redirect.contains_key(t)
            }
            _ => true,
        }),
        "constant substitution Def targets must be un-overridden"
    );
}

/// Plain `name = v`.
///
/// TLC (`SpecProcessor.processConfig`) looks the name up among the constants
/// and definitions of the root module (and its EXTENDS closure) and assigns
/// only what it finds there; an assignment that names something else — an
/// undeclared name, a variable, or a definition that only exists inside an
/// INSTANCEd module — is silently ignored.
fn bind_plain_value(prog: &mut Program, out: &mut CfgBindings, plain_bound: &mut HashSet<DefId>, name: &str, v: Value) {
    match prog.lookup_root(name) {
        Some(RootSymbol::Const(c)) => out.consts[c.idx()] = Some(ConstVal::Value(v)),
        Some(RootSymbol::Def(d)) => {
            for c in prog.def_copies(d) {
                out.def_value.insert(c, v.clone());
                plain_bound.insert(c);
            }
        }
        _ => {}
    }
}

/// `F(a1, ..., an) = v`: one entry of operator constant F's table (TLC's
/// SpecProcessor.makeConstantTable: all entries take the same number of
/// arguments). Other names are ignored, as by `bind_plain_value`.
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

/// Plain `name <- target` (either a definition redirect or a fixed value).
/// Records every bound `DefId` in `plain_bound` so module-scoped body bindings
/// cannot overwrite plain node bindings (TLC precedence).
fn bind_plain_subst(
    prog: &mut Program,
    out: &mut CfgBindings,
    plain_bound: &mut HashSet<DefId>,
    name: &str,
    target: SubstTarget,
) -> EResult<()> {
    match prog.lookup_root(name) {
        Some(RootSymbol::Const(c)) => {
            out.consts[c.idx()] = Some(match target {
                SubstTarget::Def(t) if prog.consts[c.idx()].arity == 0 => ConstVal::Def(t),
                SubstTarget::Def(t) => ConstVal::Op(OpRef::Def(t)),
                SubstTarget::Value(v) => ConstVal::Value(v),
            });
        }
        Some(RootSymbol::Def(d)) => {
            // Also inside every instance of the defining module (TLC
            // overrides the OpDefNode their bodies share), but not `I!F`
            // (docs/compat.md D-23).
            for c in prog.def_copies(d) {
                plain_bound.insert(c);
                apply_def_target(out, c, &target);
            }
        }
        _ => {
            let ds = prog.defs_named(name);
            if ds.is_empty() {
                return Err(EvalError::new(format!("cfg: unknown constant `{name}`")));
            }
            for c in ds {
                plain_bound.insert(c);
                apply_def_target(out, c, &target);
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

        // Scoped substitution targeting an assigned root constant or predefined value binds
        // `SubOp` (and its `S!SubOp` entry) directly to that value; plain substitutions run
        // before module-scoped ones even when written after them in `.cfg`.
        let (_dir, mut prog) = load_files("eval-cfg-scoped-val", "DirectCfg.tla", &files);
        let cfg =
            parse_cfg("CONSTANT D = 1\nCONSTANT SubOp <- [SubMod] D\nCONSTANT C <- BOOLEAN\nCONSTANT F <- TRUE\nCONSTANT BinOp <- FALSE\n")
                .unwrap();
        let bound = bind_cfg(&mut prog, &cfg).expect("scoped const and predefined value targets");
        let sub_id = match prog.lookup_root("SubOp") {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected SubOp def, got {other:?}"),
        };
        let c_id = match prog.lookup_root("C") {
            Some(RootSymbol::Const(c)) => c,
            other => panic!("expected C const, got {other:?}"),
        };
        let f_id = match prog.lookup_root("F") {
            Some(RootSymbol::Const(c)) => c,
            other => panic!("expected F const, got {other:?}"),
        };
        let bin_id = match prog.lookup_root("BinOp") {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected BinOp def, got {other:?}"),
        };
        assert_eq!(bound.def_value.get(&sub_id), Some(&Value::Int(1)));
        assert_eq!(bound.def_value.get(&bin_id), Some(&Value::FALSE));
        assert!(matches!(&bound.consts[f_id.idx()], Some(ConstVal::Value(Value::Bool(true)))));
        let expected_bool_set = Value::set_from(vec![Value::FALSE, Value::TRUE]).unwrap();
        assert!(matches!(&bound.consts[c_id.idx()], Some(ConstVal::Value(v)) if v == &expected_bool_set));

        // Scoped substitution before plain substitution (`SubOp <- [SubMod] D` then `D <- TRUE`),
        // and superseding an earlier `=` with a `<-` redirect clears `def_value`.
        let (_dir, mut prog) = load_files("eval-cfg-order", "DirectCfg.tla", &files);
        let cfg = parse_cfg("CONSTANT SubOp <- [SubMod] D\nCONSTANT D <- TRUE\nCONSTANT NullOp = 42\nCONSTANT NullOp <- SubOp\n").unwrap();
        let bound = bind_cfg(&mut prog, &cfg).expect("plain before scoped and mutual exclusion");
        let sub_id = match prog.lookup_root("SubOp") {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected SubOp def, got {other:?}"),
        };
        let null_id = match prog.lookup_root("NullOp") {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected NullOp def, got {other:?}"),
        };
        assert_eq!(bound.def_value.get(&sub_id), Some(&Value::TRUE));
        assert!(!bound.def_value.contains_key(&null_id));
        // `SubOp` carries a module-scoped value override, so single-hop `NullOp <- SubOp`
        // targets `SubOp`'s un-overridden original-body clone rather than chasing `[SubMod]`.
        let null_target = *bound.def_redirect.get(&null_id).expect("NullOp redirect");
        assert_eq!(Some(&null_target), bound.section_orig.get(&sub_id));
        assert!(!bound.def_value.contains_key(&null_target));
        assert_eq!(&*prog.defs[null_target.idx()].name, "SubOp");

        // Unassigned constant RHS (scoped), unknown RHS, and variable RHS preserve errors.
        let (_dir, mut prog) = load_files("eval-cfg-scoped-unbound", "DirectCfg.tla", &files);
        let cfg = parse_cfg("CONSTANT SubOp <- [SubMod] D\n").unwrap();
        let err = bind_cfg(&mut prog, &cfg).err().expect("expected error");
        assert_eq!(err.message, "cfg: the constant `D` substituted for `SubOp` has no value");

        for (cfg_src, rhs) in
            [("CONSTANT C <- Missing\n", "Missing"), ("CONSTANT SubOp <- [SubMod] Missing\n", "Missing"), ("CONSTANT C <- x\n", "x")]
        {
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

        // Plain value substitution `Val <- FALSE` preserves D-23 (`S!Val` keeps 1, `S!Wrap` sees FALSE);
        // module-scoped `Val <- [SubMod] FALSE` overrides both.
        let plain_val = "CONSTANT Val <- FALSE\nINIT Init\nNEXT Next\n";
        assert_eq!(eval_def(plain_val, "Direct"), Value::Int(1));
        assert_eq!(eval_def(plain_val, "Indirect"), Value::FALSE);

        let scoped_val = "CONSTANT Val <- [SubMod] FALSE\nINIT Init\nNEXT Next\n";
        assert_eq!(eval_def(scoped_val, "Direct"), Value::FALSE);
        assert_eq!(eval_def(scoped_val, "Indirect"), Value::FALSE);

        // Plain node binding beats module-scoped body binding on root & `S!Wrap`, while
        // direct `S!Val` (entry node) still observes the module-scoped body binding
        // regardless of `.cfg` directive order (`<-` or `=`).
        for combined in [
            "CONSTANT Val <- TRUE\nCONSTANT Val <- [SubMod] FALSE\nINIT Init\nNEXT Next\n",
            "CONSTANT Val <- [SubMod] FALSE\nCONSTANT Val <- TRUE\nINIT Init\nNEXT Next\n",
            "CONSTANT Val = TRUE\nCONSTANT Val <- [SubMod] FALSE\nINIT Init\nNEXT Next\n",
            "CONSTANT Val <- TRUE\nCONSTANT Val = [SubMod] FALSE\nINIT Init\nNEXT Next\n",
            "CONSTANT Val = TRUE\nCONSTANT Val = [SubMod] FALSE\nINIT Init\nNEXT Next\n",
        ] {
            assert_eq!(eval_def(combined, "Direct"), Value::FALSE, "S!Val for {combined}");
            assert_eq!(eval_def(combined, "Indirect"), Value::TRUE, "S!Wrap for {combined}");
        }
    }

    #[test]
    fn bind_cfg_keeps_redirects_single_hop_acyclic_and_separates_section_bodies() {
        let m1 = "---- MODULE M1 ----\nF(a) == a = 99\n====\n";
        let m2 = "---- MODULE M2 ----\nG(a) == a = 0\nH(a) == a = 42\n====\n";
        let root = r#"---- MODULE CycleCfg ----
EXTENDS M1, M2
CONSTANT P(_), Q(_)
VARIABLE x
I1 == INSTANCE M1
CallF == F(0)
CallIF == I1!F(0)
CallP == P(0)
CallG == G(0)
Inv == 1 = 2
WrapInv == Inv
Init == x = 0
Next == UNCHANGED x
====
"#;
        let files = [("M1.tla", m1), ("M2.tla", m2), ("CycleCfg.tla", root)];
        let eval_def = |cfg_src: &str, def_name: &str| -> Value {
            let (_dir, mut prog) = load_files("eval-cfg-cycle", "CycleCfg.tla", &files);
            let target = match prog.lookup_root(def_name) {
                Some(RootSymbol::Def(d)) => d,
                other => panic!("expected def {def_name}, got {other:?}"),
            };
            let cfg = parse_cfg(cfg_src).unwrap();
            let ip = crate::interp::Interp::new(prog, cfg).unwrap();
            ip.eval_def_in_state(target, &[]).unwrap()
        };

        // Self-redirect identity (`P <- F; F <- [M1] P`): terminates and evaluates original F.
        let self_cycle = "CONSTANT P <- F\nCONSTANT Q <- G\nCONSTANT F <- [M1] P\nINIT Init\nNEXT Next\n";
        assert_eq!(eval_def(self_cycle, "CallF"), Value::FALSE);
        assert_eq!(eval_def(self_cycle, "CallIF"), Value::FALSE);

        // 2-cycle across modules (`F <- [M1] G; G <- [M2] F`) and via constants: single-hop!
        for two_cycle in [
            "CONSTANT P <- F\nCONSTANT Q <- G\nCONSTANT F <- [M1] G\nCONSTANT G <- [M2] F\nINIT Init\nNEXT Next\n",
            "CONSTANT P <- G\nCONSTANT Q <- F\nCONSTANT F <- [M1] P\nCONSTANT G <- [M2] Q\nINIT Init\nNEXT Next\n",
        ] {
            assert_eq!(eval_def(two_cycle, "CallF"), Value::TRUE, "F -> orig G: {two_cycle}");
            assert_eq!(eval_def(two_cycle, "CallG"), Value::FALSE, "G -> orig F: {two_cycle}");
        }

        // Single-hop non-chaining: `P <- G; F <- [M1] G; G <- [M2] TRUE` -> P and F see orig G (TRUE on 0? wait a=0 -> TRUE),
        // while `G <- [M2] FALSE` makes G return FALSE and P/F still evaluate orig G (`0 = 0` -> TRUE).
        let scoped_target = "CONSTANT P <- G\nCONSTANT Q <- F\nCONSTANT F <- [M1] G\nCONSTANT G <- [M2] FALSE\nINIT Init\nNEXT Next\n";
        assert_eq!(eval_def(scoped_target, "CallG"), Value::FALSE);
        assert_eq!(eval_def(scoped_target, "CallP"), Value::TRUE);
        assert_eq!(eval_def(scoped_target, "CallF"), Value::TRUE);

        // Top-level section_def bypasses module-scoped override while wrapper calls observe it.
        let (_dir, mut prog) = load_files("eval-cfg-section-orig", "CycleCfg.tla", &files);
        let inv_id = match prog.lookup_root("Inv") {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected Inv, got {other:?}"),
        };
        let wrap_id = match prog.lookup_root("WrapInv") {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected WrapInv, got {other:?}"),
        };
        let cfg = parse_cfg("CONSTANT P <- F\nCONSTANT Q <- G\nCONSTANT Inv <- [CycleCfg] TRUE\nINIT Init\nNEXT Next\n").unwrap();
        let ip = crate::interp::Interp::new(prog, cfg).unwrap();
        assert_eq!(ip.eval_def_in_state(ip.section_def(inv_id), &[]).unwrap(), Value::FALSE);
        assert_eq!(ip.eval_def_in_state(wrap_id, &[]).unwrap(), Value::TRUE);

        // Detached builtin dispatch: `Size <- Len` / `CSize <- Len` + `Len <- [Sequences] Limit`
        // preserves original `Len` (`1`) on detached targets while direct `Len` observes `Limit` (`0`),
        // and 0-ary `MyNat <- Nat` + `Nat <- [Naturals] Small` preserves original `Nat`.
        let builtin_tla = r#"---- MODULE BuiltinDetach ----
EXTENDS Naturals, Sequences
CONSTANT Limit, CSize(_)
VARIABLE x
Size(a) == 0
Small == {0}
MyNat == {}
CallSize == Size(<<1>>)
CallCSize == CSize(<<1>>)
CallLen == Len(<<1>>)
CheckNat == (1 \in MyNat) /\ ~(1 \in Nat)
Init == x = 0
Next == UNCHANGED x
====
"#;
        let (_dir, mut prog) = load_files("eval-cfg-builtin-detach", "BuiltinDetach.tla", &[("BuiltinDetach.tla", builtin_tla)]);
        let lookup = |p: &mut Program, n: &str| match p.lookup_root(n) {
            Some(RootSymbol::Def(d)) => d,
            other => panic!("expected def {n}, got {other:?}"),
        };
        let call_size = lookup(&mut prog, "CallSize");
        let call_csize = lookup(&mut prog, "CallCSize");
        let call_len = lookup(&mut prog, "CallLen");
        let check_nat = lookup(&mut prog, "CheckNat");
        let cfg = parse_cfg(
            "\
CONSTANT Limit = 0
CONSTANT Size <- Len
CONSTANT CSize <- Len
CONSTANT Len <- [Sequences] Limit
CONSTANT MyNat <- Nat
CONSTANT Nat <- [Naturals] Small
INIT Init
NEXT Next
",
        )
        .unwrap();
        let ip = crate::interp::Interp::new(prog, cfg).unwrap();
        assert_eq!(ip.eval_def_in_state(call_size, &[]).unwrap(), Value::Int(1));
        assert_eq!(ip.eval_def_in_state(call_csize, &[]).unwrap(), Value::Int(1));
        assert_eq!(ip.eval_def_in_state(call_len, &[]).unwrap(), Value::Int(0));
        assert_eq!(ip.eval_def_in_state(check_nat, &[]).unwrap(), Value::TRUE);
    }
}
