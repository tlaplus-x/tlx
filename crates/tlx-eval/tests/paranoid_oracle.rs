//! `TLX_PARANOID=1` reference-oracle canary (docs/development-standards.md
//! CODE-19).
//!
//! The interpreter has two evaluation routings. Normally `eval` installs and
//! runs the `code.rs` fast path and a `{x \in S : P}` set filter compiles the
//! `seqfilter` / `subsetfilter` plans; under `TLX_PARANOID=1` the same
//! expressions must route through the plain `eval_tree` walker and the
//! unpruned reference enumeration, so compiled execution is cross-checked
//! against the reference semantics rather than against another fast path.
//!
//! The probes read existing state only (`Interp::compiled_code_count`,
//! `Interp::has_compiled_code`, `CustomSet::diagnostic_routes`): no counter
//! or branch was added to a non-paranoid hot path.

use std::sync::Arc;

use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_eval::Interp;
use tlx_sema::hir::{DefId, DefKind, Expr, ExprKind, OpRef};
use tlx_sema::Program;
use tlx_value::lazy::LazySet;
use tlx_value::Value;

const SPEC: &str = "\
EXTENDS Naturals, Sequences, FiniteSets, TLC\nArena == 1 + 2 * 3
SeqFilter == {x \\in [1..2 -> 1..3] : x[1] + x[2] = 4}
SubsetFilter == {E \\in SUBSET {1, 2} : 1 \\in E}
ExistsSubset == \\E E \\in SUBSET (1..15) : 1 \\in E /\\ Cardinality(E) > 100
";

/// The id of the zero-ary definition `name`.
fn def_id(ip: &Interp, name: &str) -> DefId {
    let i = ip.prog.defs.iter().position(|d| &*d.name == name).unwrap_or_else(|| panic!("{name} not defined"));
    DefId(u32::try_from(i).expect("definition index"))
}

/// The body of the zero-ary definition `name`.
fn body<'a>(ip: &'a Arc<Interp>, name: &str) -> &'a Expr {
    let DefKind::Op(e) = &ip.prog.defs[def_id(ip, name).idx()].kind else { panic!("{name} is not an operator") };
    e
}

/// Evaluate the zero-ary definition `name`.
fn eval(ip: &Arc<Interp>, name: &str) -> Value {
    let e = Expr::new(ExprKind::Apply { op: OpRef::Def(def_id(ip, name)), args: vec![] }, Default::default());
    ip.eval(&e, &Env::default(), &Ctx::NONE).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The evaluator fast-path plans a lazy set installed while enumerating.
fn routes(value: &Value) -> &'static [&'static str] {
    match value {
        Value::LazySet(l) => match &**l {
            LazySet::Custom(c) => c.diagnostic_routes(),
            _ => &[],
        },
        _ => &[],
    }
}

/// Force the lazy set to enumerate, then return its elements.
fn enumerate(value: &Value) -> Vec<Value> {
    match value {
        Value::LazySet(l) => match &**l {
            LazySet::Custom(c) => c.enumerate().expect("finite").expect("enumerable"),
            _ => panic!("expected a lazy set filter"),
        },
        _ => panic!("expected a lazy set filter"),
    }
}

#[test]
fn paranoid_routing_uses_the_reference_oracle() {
    let dir = tlx_testkit::TempDir::new("paranoid-oracle");
    let path = dir.write("ParanoidOracle.tla", &tlx_testkit::module("ParanoidOracle", SPEC));
    let load = |paranoid: bool| -> Arc<Interp> {
        let prog = Program::load(&path, &[]).expect("load spec");
        let mut ip = Interp::new(prog, Default::default()).expect("interp");
        // Set the mode explicitly: the process TLX_PARANOID knob must not
        // decide which side of this comparison is the normal-mode control.
        Arc::get_mut(&mut ip).expect("unique Interp").set_paranoid(paranoid);
        ip
    };
    let fast = load(false);
    let reference = load(true);

    // Arena expressions: normal evaluation installs `code.rs`, the reference
    // routing never does.
    assert!(!fast.is_paranoid());
    assert_eq!(eval(&fast, "Arena"), Value::Int(7));
    assert!(fast.has_compiled_code(body(&fast, "Arena")), "normal mode must compile the evaluated expression");
    assert!(fast.compiled_code_count() > 0, "normal mode must install fast-path code");

    assert!(reference.is_paranoid());
    assert_eq!(eval(&reference, "Arena"), Value::Int(7));
    assert!(!reference.has_compiled_code(body(&reference, "Arena")), "paranoid mode must bypass code.rs");
    assert_eq!(reference.compiled_code_count(), 0, "paranoid mode must leave the code cache empty");

    // Sequence set filter: the normal routing installs `seqfilter`; the
    // reference routing keeps the unpruned enumeration and yields the same
    // elements.
    let fast_seq = eval(&fast, "SeqFilter");
    let ref_seq = eval(&reference, "SeqFilter");
    let fast_seq_elems = enumerate(&fast_seq);
    let ref_seq_elems = enumerate(&ref_seq);
    assert_eq!(fast_seq_elems, ref_seq_elems, "seqfilter and reference enumeration must agree");
    assert_eq!(routes(&fast_seq), &["seqfilter"][..], "normal mode must install the seqfilter plan");
    assert!(routes(&ref_seq).is_empty(), "paranoid mode must not install the seqfilter plan");

    // Subset set filter: same contract for `subsetfilter`.
    let fast_sub = eval(&fast, "SubsetFilter");
    let ref_sub = eval(&reference, "SubsetFilter");
    let fast_sub_elems = enumerate(&fast_sub);
    let ref_sub_elems = enumerate(&ref_sub);
    assert_eq!(fast_sub_elems, ref_sub_elems, "subsetfilter and reference enumeration must agree");
    assert_eq!(routes(&fast_sub), &["subsetfilter"][..], "normal mode must install the subsetfilter plan");
    assert!(routes(&ref_sub).is_empty(), "paranoid mode must not install the subsetfilter plan");

    // Existential quantifier through `Interp::eval`: this is the tree
    // quantifier path (`for_each_binding`), so it checks the `eval_tree`
    // routing and the empty code cache, not the action-enumeration pruning
    // decision (covered separately below).
    assert!(!fast.is_reference_eval());
    assert_eq!(eval(&fast, "ExistsSubset"), Value::Bool(false));
    assert!(reference.without_effects(|| reference.is_reference_eval()), "the cross-check must be the reference evaluation");
    assert_eq!(reference.without_effects(|| eval(&reference, "ExistsSubset")), Value::Bool(false));
    assert_eq!(reference.compiled_code_count(), 0, "the reference routing must not compile code.rs");
}

/// A streamed powerset in an *action* binder, which is where
/// `enumerate::binders` decides whether to install `ExistsSubsetPlan`.
/// `Interp::eval` uses the tree quantifier path and never reaches that
/// decision, so this canary enumerates real successors in both modes and
/// checks the shared decision (`prunes_powerset_binder`) as well as the
/// preserved successor values.
#[test]
fn paranoid_routing_reaches_the_action_powerset_pruning_decision() {
    let dir = tlx_testkit::TempDir::new("paranoid-action");
    let src = tlx_testkit::module(
        "ParanoidAction",
        "EXTENDS Naturals, FiniteSets, TLC\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == \\E E \\in SUBSET (1..15) : 1 \\in E /\\ Cardinality(E) = 2 /\\ x' = x\n",
    );
    let path = dir.write("ParanoidAction.tla", &src);
    let cfg = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").expect("cfg");
    let mut ip = Interp::new(Program::load(&path, &[]).expect("load spec"), cfg).expect("interp");
    Arc::get_mut(&mut ip).expect("unique interpreter").set_paranoid(false);
    let model = tlx_eval::InterpModel::new(ip).expect("model");

    let next = body(&model.ip, "Next");
    let ExprKind::Quant { kind: tlx_sema::hir::QuantKind::Exists, bounds, body } = &*next.kind else {
        panic!("Next is not an existential: {:?}", next.kind);
    };
    let bound = &bounds[0];
    assert!(
        model.ip.prunes_powerset_binder(bound, body, &Env::default()),
        "normal action enumeration must install the powerset pruning plan"
    );
    assert!(
        !model.ip.without_effects(|| model.ip.prunes_powerset_binder(bound, body, &Env::default())),
        "reference evaluation must not install the powerset pruning plan"
    );

    let mut init = Vec::new();
    model
        .init_states_until(&mut |s| {
            init.push(s);
            false
        })
        .expect("initial state");
    let state = init.pop().expect("one initial state");
    let actions = model.actions().len();
    assert!(actions > 0, "the model has a next-state action");
    let mut normal = Vec::new();
    for i in 0..actions {
        model
            .successors_of(&state, i, &mut |s, _| {
                normal.push(s.vals.to_vec());
                true
            })
            .expect("normal successors");
    }
    let mut reference = Vec::new();
    model.ip.without_effects(|| {
        for i in 0..actions {
            model
                .successors_of(&state, i, &mut |s, _| {
                    reference.push(s.vals.to_vec());
                    true
                })
                .expect("reference successors");
        }
    });
    normal.sort();
    reference.sort();
    assert!(!normal.is_empty(), "the powerset has solutions, so the pruning decision is reached");
    assert_eq!(normal, reference, "pruning must preserve the enumerated successors");
}
