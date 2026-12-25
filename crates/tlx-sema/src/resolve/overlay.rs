//! CLI synthetic-overlay injection (`-inv` / `-postCondition` expressions).
//!
//! An overlay is parsed as a synthetic module extending the root module,
//! resolved and level-checked without perturbing the intern order of the
//! user's modules.

use std::path::PathBuf;
use std::sync::Arc;

use tlx_front::ast::{self, FileId, Span};

use super::{err, Program, SemaError, Sym, ROOT_CTX};
use crate::hir::{DefId, DefKind};
use crate::source::ModuleOrigin;

impl Program {
    /// Whether `file` was added by a synthetic CLI `-inv` / `-invlevel`
    /// overlay (or loaded solely for one).
    pub fn is_cli_overlay_file(&self, file: FileId) -> bool {
        self.cli_overlay_files.contains(&file)
    }

    /// Return `prefix` if unused in the root module's scope and loaded module
    /// table, otherwise `prefix1`, `prefix2`, ...
    pub fn fresh_root_name(&self, prefix: &str) -> String {
        let root_sc = self.scope_of.get(&(ROOT_CTX, self.root_mod));
        let used = |cand: &str| self.mod_by_name.contains_key(cand) || root_sc.is_some_and(|&sc| self.scopes[sc].names.contains_key(cand));
        if !used(prefix) {
            return prefix.to_string();
        }
        for i in 1usize.. {
            let cand = format!("{prefix}{i}");
            if !used(&cand) {
                return cand;
            }
        }
        unreachable!()
    }

    /// Parse, name-check, resolve, and level-check a CLI `-inv` / `-invlevel`
    /// expression inside a synthetic module that `EXTENDS` the root module,
    /// registering its 0-ary definition in the root scope without perturbing
    /// the intern order of the user's modules.
    pub fn add_cli_invariant_expr(&mut self, expr: &str, idx: usize) -> Result<String, Vec<SemaError>> {
        let mod_name = self.fresh_root_name(&format!("__DebuggerModule__{idx}"));
        let op_name = self.fresh_root_name(&format!("__DebuggerExpr__{idx}"));
        let root_name = self.mods[self.root_mod].name.clone();
        let src: Arc<str> = format!("---- MODULE {mod_name} ----\nEXTENDS {root_name}\n{op_name} ==\n{expr}\n====\n").into();

        let start_file = self.files.len();
        let start_mod = self.mods.len();
        let start_ctx = self.ctxs.len();
        let start_def = self.defs.len();

        let path = PathBuf::from(format!("<cli>/{mod_name}.tla"));
        let (file, parsed) = self.parse_source_file(path, src, ModuleOrigin::User);
        self.cli_overlay_files.push(file);

        let ms = match parsed {
            Ok(ms) => ms,
            Err(es) => return Err(self.annotate_files(es)),
        };
        let valid_single_expr = ms.len() == 1
            && ms[0].proofs.is_empty()
            && ms[0].units.len() == 1
            && matches!(
                &ms[0].units[0],
                ast::Unit::OpDef(od) if &*od.name.name == op_name.as_str() && od.params.is_empty()
            );
        if !valid_single_expr {
            let span = ms.first().map_or_else(Span::default, |m| m.span);
            return Err(self.annotate_files(vec![err(span, "expected a single TLA+ expression for -inv")]));
        }
        let syn_mod = self.register_module(ms.into_iter().next().unwrap(), false, None);

        self.check_names_from(start_mod);
        if self.errors.is_empty() {
            let syn_sc = self.scope(ROOT_CTX, syn_mod);
            self.resolve_everything();
            if self.errors.is_empty() {
                self.check_levels_from(start_ctx, start_def);
            }
            for fid in (start_file + 1)..self.files.len() {
                self.cli_overlay_files.push(FileId(fid as u32));
            }
            if !self.errors.is_empty() {
                return Err(self.take_load_errors());
            }
            self.index_defs_from(start_def);
            self.annotate_warnings();
            let sym = *self.scopes[syn_sc].names.get(op_name.as_str()).expect("synthetic CLI invariant definition");
            let root_sc = self.scope(ROOT_CTX, self.root_mod);
            self.scopes[root_sc].names.insert(Arc::from(op_name.as_str()), sym);
            Ok(op_name)
        } else {
            for fid in (start_file + 1)..self.files.len() {
                self.cli_overlay_files.push(FileId(fid as u32));
            }
            Err(self.take_load_errors())
        }
    }

    /// Look up an already-resolved definition named `name` in the root-context
    /// scope of module `module` (used for CLI `-postCondition mod!oper`).
    pub fn lookup_module_def(&self, module: &str, name: &str) -> Option<DefId> {
        let &m = self.mod_by_name.get(module)?;
        let &sc = self.scope_of.get(&(ROOT_CTX, m))?;
        match self.scopes[sc].names.get(name)? {
            Sym::Def(d) => (!matches!(self.defs[d.idx()].kind, DefKind::Pending)).then_some(*d),
            _ => None,
        }
    }
}
