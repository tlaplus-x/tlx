//! The IR executor reports an error (and the compiled tier then bails out
//! to the interpreter) wherever the generated C does: an error evaluating
//! the index of an EXCEPT, and an unknown union tag when re-encoding or
//! ranking a union value. It must neither swallow the error nor panic.

use std::sync::Arc;

use tlx_compile::exec::fast;
use tlx_compile::ir::{ActionFn, Expr, ExprKind, IndexMap, SlotLayout, Stmt, Ty};
use tlx_compile::types::Typing;
use tlx_eval::Interp;
use tlx_layout::{Layout, Shape};

const SPEC: &str = r#"---- MODULE ExecErrors ----
VARIABLES u, f
Init == u = 0 /\ f = <<0, 0, 0>>
Next == UNCHANGED <<u, f>>
====
"#;

/// The interpreter of the spec, and a typing where `u` is a union of
/// integers 0..1 and booleans, and `f` a triple of integers 0..1.
fn setup(name: &str) -> (Arc<Interp>, Typing) {
    let ip = tlx_testkit::spec::interpreter(name, SPEC, "INIT Init\nNEXT Next\n");
    let bit = Shape::Int { lo: 0, hi: 1 };
    let union = Shape::Union(vec![bit.clone(), Shape::Bool].into());
    let triple = Shape::Tuple(vec![bit.clone(); 3].into());
    (ip, Typing::new(Arc::new(Layout::new(vec![union, triple]))))
}

/// Run `let t0 = value in stop` on state `words` (where variable `u` has
/// union tag `tag`): the executor's result.
fn eval_in(ip: &Arc<Interp>, typing: &Typing, value: Expr, tag: u64) -> Result<(), String> {
    let mut words = vec![0u64; typing.layout.words];
    let off0 = typing.var_word_range(0).expect("union variable is word-aligned").start;
    words[off0] = tag;
    words[off0 + 1] = 1;
    let f = ActionFn {
        name: "test".into(),
        params: vec![],
        temps: vec![value.ty],
        body: Stmt::Let { temp: 0, value, body: Box::new(Stmt::Stop) },
    };
    let program = fast::Program::new(typing);
    let action = program.action(typing, &f).expect("closure compilation");

    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
    unsafe { fast::run_action_words(&fast::Run::words(ip, typing, &program, 1), &action, &words, &mut |_| Ok(true)) }
        .map(|_| ())
        .map_err(|error| error.into_message())
}

#[test]
fn except_index_reports_an_index_error() {
    let (ip, mut typing) = setup("except");
    let f = Expr::new(typing.var_ty(1), ExprKind::Var(1));
    let bit = typing.id(&Shape::Int { lo: 0, hi: 1 });
    let fail = |ty| Expr::new(ty, ExprKind::Fail("index failed".into()));
    let value = Expr::new(Ty::Enc(bit), ExprKind::ConstWords(vec![1u64].into()));
    let except = |arg: Expr| {
        let kind = ExprKind::ExceptIndex {
            base: f.clone(),
            arg,
            map: IndexMap::IntRange { lo: 1, n: 3 },
            slot: SlotLayout::of_fixed(&Shape::Int { lo: 0, hi: 1 }, 3),
            value: value.clone(),
        };
        Expr::new(f.ty, kind)
    };
    // An index outside the domain leaves the function unchanged (TLC)...
    let outside = Expr::new(Ty::Int, ExprKind::Const(tlx_value::Value::Int(7)));
    assert_eq!(eval_in(&ip, &typing, except(outside), 0), Ok(()));
    // ... but an error evaluating the index is an error.
    assert!(eval_in(&ip, &typing, except(fail(Ty::Int)), 0).is_err());
}

/// `Recode` and `RankUnion` of variable `u` (a union of two arms of two
/// values each).
fn union_exprs(typing: &mut Typing) -> (Expr, Expr) {
    let u = Expr::new(typing.var_ty(0), ExprKind::Var(0));
    let target = typing.id(&Shape::Int { lo: 0, hi: 3 });
    // Codes: 0..1 for the integers, 2..3 for the booleans.
    let recode = Expr::new(
        Ty::Enc(target),
        ExprKind::Recode { x: u.clone(), arm_base: vec![0, 2].into(), table: vec![0, 1, 2, 3].into(), words: 1 },
    );
    let rank = Expr::new(Ty::Int, ExprKind::RankUnion { x: u, arms: vec![Arc::from(vec![2u64]), Arc::from(vec![2u64])].into() });
    (recode, rank)
}

#[test]
fn recode_of_an_unknown_union_tag_is_an_error() {
    let (ip, mut typing) = setup("recode");
    let (recode, _) = union_exprs(&mut typing);
    for tag in [0, 1] {
        assert_eq!(eval_in(&ip, &typing, recode.clone(), tag), Ok(()));
    }
    // A tag beyond the arms (here one whose wrapped-around code would be
    // valid): an error, as in the generated C.
    assert!(eval_in(&ip, &typing, recode, 2).is_err());
}

#[test]
fn rank_of_an_unknown_union_tag_is_an_error() {
    let (ip, mut typing) = setup("rank");
    let (_, rank) = union_exprs(&mut typing);
    for tag in [0, 1] {
        assert_eq!(eval_in(&ip, &typing, rank.clone(), tag), Ok(()));
    }
    // (Not a panic.)
    assert!(eval_in(&ip, &typing, rank, 2).is_err());
}

/// Lower the single action of `spec` with the given `shapes`, verify its IR,
/// and return `(ip, typing, action_fn)`.
fn lower_single_action(name: &str, spec: &str, shapes: Vec<Shape>) -> (Arc<Interp>, Typing, ActionFn) {
    let model = tlx_testkit::spec::load(spec, "INIT Init\nNEXT Next\n");
    let typing = Typing::new(Arc::new(Layout::new(shapes)));
    assert_eq!(model.actions().len(), 1, "{name}: expected 1 action");
    let mut lw = tlx_compile::lower::Lowerer::with_typing(&model.ip, typing);
    let action = lw.lower_action(&model.actions()[0]).expect("lower_action");
    let typing = lw.into_typing();
    let actions = [Some(action.clone())];
    tlx_compile::verify::Program::new(&typing, None, &actions, &[], &[]).expect("IR verification");
    (model.ip.clone(), typing, action)
}

#[test]
fn action_fn_app_domain_and_arity_checks_in_ir_and_cgen() {
    // 1. Out-of-domain inline FnApp fails in IR executor.
    let ood_spec = r#"---- MODULE ActionFnAppOod ----
VARIABLE v
Init == v = 0
Next == [x \in {1, 2} |-> v' = x][3]
====
"#;
    let (ip, typing, action) = lower_single_action("ActionFnAppOod", ood_spec, vec![Shape::Int { lo: 0, hi: 2 }]);
    let words = vec![0u64; typing.layout.words];
    let prog = fast::Program::new(&typing);
    let compiled = prog.action(&typing, &action).expect("compile");
    // SAFETY: valid state words matching layout.
    let res = unsafe { fast::run_action_words(&fast::Run::words(&ip, &typing, &prog, 1), &compiled, &words, &mut |_| Ok(true)) };
    assert!(res.is_err(), "out-of-domain action FnApp must fail in IR executor");

    // 2. Typed interval in-domain FnApp compiles natively in CGen with zero fallback.
    let ok_spec = r#"---- MODULE ActionFnAppTypedNative ----
EXTENDS Naturals
VARIABLE v
Init == v = 1
Next == [i \in 1..3 |-> v' = i][v]
====
"#;
    let (ip, typing, action) = lower_single_action("ActionFnAppTypedNative", ok_spec, vec![Shape::Int { lo: 1, hi: 3 }]);
    let actions = [Some(action.clone())];
    let vprog = tlx_compile::verify::Program::new(&typing, None, &actions, &[], &[]).expect("IR verification");
    let plan = tlx_compile::native_plan::build_plan(&vprog, None, None);
    let _src = tlx_compile::cgen::CGen::new(&vprog).library(&plan, &["Next".into()], &[]).expect("C library");
    assert_eq!(plan.native.actions, vec![true], "typed interval action FnApp must lower to pure native C without fallback");
    assert!(plan.sites.is_empty(), "typed interval action FnApp should not require mixed-mode host regions");
    let mut words = vec![0u64; typing.layout.words];
    typing.layout.encode_var_semantic(0, &tlx_value::Value::Int(2), &mut words).unwrap();
    let prog = fast::Program::new(&typing);
    let compiled = prog.action(&typing, &action).expect("compile");
    let mut emitted = Vec::new();
    // SAFETY: valid encoded state words matching layout.
    unsafe {
        fast::run_action_words(&fast::Run::words(&ip, &typing, &prog, 1), &compiled, &words, &mut |s1| {
            emitted.push(typing.layout.decode_var(0, s1));
            Ok(true)
        })
    }
    .expect("in-domain action FnApp succeeds");
    assert_eq!(emitted, vec![tlx_value::Value::Int(2)]);

    // 3. Counted-branch FnApp (`count_fn_app`) rejects out-of-domain argument.
    let counted_spec = r#"---- MODULE ActionFnAppCounted ----
VARIABLE v
Init == v = 0
Next == [i \in {1} |-> (i = 1 \/ i = 2)][2] /\ v' = 0
====
"#;
    let (ip, typing, action) = lower_single_action("ActionFnAppCounted", counted_spec, vec![Shape::Int { lo: 0, hi: 1 }]);
    let words = vec![0u64; typing.layout.words];
    let prog = fast::Program::new(&typing);
    let compiled = prog.action(&typing, &action).expect("compile");
    // SAFETY: valid state words matching layout.
    let res = unsafe { fast::run_action_words(&fast::Run::words(&ip, &typing, &prog, 1), &compiled, &words, &mut |_| Ok(true)) };
    assert!(res.is_err(), "out-of-domain counted-branch FnApp must fail in IR executor");

    // 4. Tuple-destructuring arity mismatch (`<<a, b>>` bound to 3-tuple) fails in IR executor.
    let tuple_spec = r#"---- MODULE ActionFnAppTupleArity ----
VARIABLE v
Init == v = 0
Next == [<<a, b>> \in {<<1, 2, 3>>} |-> v' = a][<<1, 2, 3>>]
====
"#;
    let (ip, typing, action) = lower_single_action("ActionFnAppTupleArity", tuple_spec, vec![Shape::Int { lo: 0, hi: 3 }]);
    let words = vec![0u64; typing.layout.words];
    let prog = fast::Program::new(&typing);
    let compiled = prog.action(&typing, &action).expect("compile");
    // SAFETY: valid state words matching layout.
    let res = unsafe { fast::run_action_words(&fast::Run::words(&ip, &typing, &prog, 1), &compiled, &words, &mut |_| Ok(true)) };
    assert!(res.is_err(), "tuple-destructuring length mismatch must fail in IR executor");
}
