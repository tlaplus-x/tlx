//! Integration tests for top-level sub-word variable packing across the
//! closure executor (`TLX_NO_NATIVE=1`), Cranelift JIT (`TLX_JIT=only`), and
//! C codegen (`TLX_JIT=0 TLX_NATIVE_SYNC=1`), cross-checked under `TLX_PARANOID=1`.

use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_compile::settings::Settings;
use tlx_layout::{Layout, Shape};
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::spec::load;
use tlx_value::{Sym, Value};

fn all_paranoid_backends() -> Vec<(&'static str, Settings)> {
    let ir = Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" | "TLX_PARANOID" => Some("1".into()),
        _ => None,
    })
    .unwrap();
    let c = Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("0".into()),
        "TLX_NATIVE_SYNC" | "TLX_PARANOID" => Some("1".into()),
        _ => None,
    })
    .unwrap();
    #[cfg(feature = "jit")]
    {
        let jit = Settings::from_lookup(|k| match k {
            "TLX_JIT" => Some("only".into()),
            "TLX_PARANOID" => Some("1".into()),
            _ => None,
        })
        .unwrap();
        vec![("ir-paranoid", ir), ("c-paranoid", c), ("jit-paranoid", jit)]
    }
    #[cfg(not(feature = "jit"))]
    {
        vec![("ir-paranoid", ir), ("c-paranoid", c)]
    }
}

fn atom_shape(names: &[&str]) -> Shape {
    let mut vs: Vec<Value> = names.iter().map(|s| Value::ModelValue(Sym::new(s))).collect();
    vs.sort();
    Shape::Atom(vs.into())
}

fn check_all_backends(src: &str, cfg: &str, layout: Arc<Layout>) -> (u64, u64, u32) {
    let base = Arc::new(load(src, cfg));
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
    let interp = explore(&*base, &opts);
    assert_eq!(interp.outcome, Outcome::Ok, "interpreter failed on spec");

    for (name, settings) in all_paranoid_backends() {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        let got = explore(&model, &opts);
        assert_eq!(got.outcome, Outcome::Ok, "{name} failed");
        assert_eq!(
            (got.stats.distinct, got.stats.generated, got.stats.depth),
            (interp.stats.distinct, interp.stats.generated, interp.stats.depth),
            "{name} stats mismatch"
        );
    }
    (interp.stats.distinct, interp.stats.generated, interp.stats.depth)
}

#[test]
fn packed_nondeterministic_backtracking_unchanged_and_enabled_across_backends() {
    let src = r#"---- MODULE PackedBacktrack ----
EXTENDS Integers
VARIABLES w, x, y, z, flag, seen
Init == w = 0 /\ x = 0 /\ y = 0 /\ z = 0 /\ flag = FALSE /\ seen = {}

\* Nondeterministic nested loops updating sibling packed variables in sequence:
\* backtracking on inner `y` must preserve outer `w'` and `x'` in the shared word!
StepBranch ==
    /\ w' \in 0..2
    /\ x' \in 0..3
    /\ \E yv \in 0..3 :
        /\ yv /= x'
        /\ y' = yv
        /\ z' = (x' + yv) % 6
    /\ flag' = (w' = x')
    /\ seen' = seen \cup {x'}

\* Partial-word coalesced UNCHANGED (x, y, z, seen) while flipping flag and w.
StepPartialUnchanged ==
    /\ flag = TRUE
    /\ w' = (w + 1) % 3
    /\ flag' = FALSE
    /\ UNCHANGED <<x, y, z, seen>>

\* Full-word coalesced UNCHANGED (all 6 packed vars) guarded by ENABLED nested scratch state.
StepEnabledGuard ==
    /\ ENABLED StepPartialUnchanged
    /\ UNCHANGED <<w, x, y, z, flag, seen>>

Next == StepBranch \/ StepPartialUnchanged \/ StepEnabledGuard

Inv == z = (x + y) % 6 \/ z = 0
ActGuard == w' <= 2 /\ z' <= 5
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nACTION_CONSTRAINT ActGuard\nCHECK_DEADLOCK FALSE\n";
    let layout = Arc::new(Layout::new(vec![
        Shape::Int { lo: 0, hi: 2 },
        Shape::Int { lo: 0, hi: 3 },
        Shape::Int { lo: 0, hi: 3 },
        Shape::Int { lo: 0, hi: 5 },
        Shape::Bool,
        Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 3 }), max_card: 4, witness: tlx_layout::SetWitness::Enumerated },
    ]));
    assert_eq!(layout.words, 1, "all 6 scalar/bitset variables must pack into 1 word");
    let (distinct, generated, _) = check_all_backends(src, cfg, layout);
    assert!(distinct > 50, "expected nontrivial reachable state space, got {distinct}");
    assert!(generated > distinct);
}

#[test]
fn packed_symmetry_factorized_and_explicit_subgroup_across_backends() {
    let atom = atom_shape(&["n1", "n2", "n3"]);
    let bset = Shape::Set { elem: Box::new(atom.clone()), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
    let layout = Arc::new(Layout::new(vec![atom.clone(), atom.clone(), bset, Shape::Bool, Shape::Int { lo: 0, hi: 2 }]));
    assert_eq!(layout.words, 1, "Atom + Atom + 3-bit Bitset + Bool + Int(0..2) must pack into 1 word");

    // 1. Factorized symmetry (Permutations(N)) + ProjectedView & standalone Symmetry.
    let src_factor = r#"---- MODULE PackedFactorSym ----
EXTENDS Integers, TLC
CONSTANT N
VARIABLES a, b, s, flag, cnt
Sym == Permutations(N)
ProjV == <<a, s, cnt>>
Init == a \in N /\ b \in N /\ s = {a} /\ flag = FALSE /\ cnt = 0
Next ==
    \/ /\ a' \in N /\ b' = a /\ s' = s \cup {a'} /\ flag' = ~flag /\ cnt' = (cnt + 1) % 3
    \/ /\ s' = s \ {b} /\ UNCHANGED <<a, b, flag, cnt>>
====
"#;
    let cfg_sym = "CONSTANT N = {n1, n2, n3}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let (d1, _, _) = check_all_backends(src_factor, cfg_sym, layout.clone());
    assert!(d1 > 5);

    let cfg_sym_view = "CONSTANT N = {n1, n2, n3}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW ProjV\nCHECK_DEADLOCK FALSE\n";
    let (d2, _, _) = check_all_backends(src_factor, cfg_sym_view, layout.clone());
    assert!(d2 > 3 && d2 <= d1);

    // 2. Explicit cyclic 3-element subgroup (PermPlan) + ProjectedView.
    let src_explicit = r#"---- MODULE PackedExplicitSym ----
EXTENDS Integers, TLC
CONSTANT N, n1, n2, n3
VARIABLES a, b, s, flag, cnt
Cycle(x) == IF x = n1 THEN n2 ELSE IF x = n2 THEN n3 ELSE n1
Sym == {
    [x \in N |-> x],
    [x \in N |-> Cycle(x)],
    [x \in N |-> Cycle(Cycle(x))]
}
ProjV == <<a, b, s>>
Init == a \in N /\ b \in N /\ s = {a} /\ flag = FALSE /\ cnt = 0
Next ==
    \/ /\ a' \in N /\ b' = a /\ s' = s \cup {a'} /\ flag' = ~flag /\ cnt' = (cnt + 1) % 3
    \/ /\ s' = s \ {b} /\ UNCHANGED <<a, b, flag, cnt>>
====
"#;
    let cfg_exp = "CONSTANT N = {n1, n2, n3}\nCONSTANT n1 = n1\nCONSTANT n2 = n2\nCONSTANT n3 = n3\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let (d3, _, _) = check_all_backends(src_explicit, cfg_exp, layout.clone());
    assert!(d3 >= d1);

    let cfg_exp_view = "CONSTANT N = {n1, n2, n3}\nCONSTANT n1 = n1\nCONSTANT n2 = n2\nCONSTANT n3 = n3\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW ProjV\nCHECK_DEADLOCK FALSE\n";
    let (d4, _, _) = check_all_backends(src_explicit, cfg_exp_view, layout);
    assert!(d4 > 3);
}

#[test]
fn syntactic_perturbation_var_order_and_range_offset_invariance() {
    let make_spec = |var_decl: &str, lo: i64, hi: i64| -> String {
        let span = hi - lo + 1;
        format!(
            r#"---- MODULE Perturb ----
EXTENDS Integers
{var_decl}
Init ==
    /\ a = {lo}
    /\ b = FALSE
    /\ c = {{}}
    /\ big_map = [i \in 0..7 |-> 0]
Next ==
    \/ /\ a' = {lo} + ((a - {lo} + 1) % {span})
       /\ b' = ~b
       /\ c' = IF b THEN c \cup {{a'}} ELSE c \ {{a}}
       /\ big_map' = [big_map EXCEPT ![a - {lo}] = (@ + 1) % 2]
    \/ /\ a' = a
       /\ b' = b
       /\ c' = c
       /\ big_map' = [big_map EXCEPT ![0] = 1 - @]
Inv == a >= {lo} /\ a <= {hi}
====
"#
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let big_map_shape = Shape::Fcn {
        dom: Arc::from((0..8).map(Value::Int).collect::<Vec<_>>()),
        range: Box::new(Shape::Int { lo: 0, hi: 1 }),
        witness: tlx_layout::FcnWitness::Interval,
        key_variants: Arc::from([]),
    };
    let narrow_for = |lo: i64, hi: i64| {
        (
            Shape::Int { lo, hi },
            Shape::Bool,
            Shape::Set {
                elem: Box::new(Shape::Int { lo, hi }),
                max_card: (hi - lo + 1) as usize,
                witness: tlx_layout::SetWitness::Enumerated,
            },
        )
    };

    // Order 1: VARIABLES a, b, big_map, c (0..3)
    let (sa0, sb0, sc0) = narrow_for(0, 3);
    let l1 = Arc::new(Layout::new(vec![sa0.clone(), sb0.clone(), big_map_shape.clone(), sc0.clone()]));
    // Order 2: VARIABLES big_map, c, a, b (0..3)
    let l2 = Arc::new(Layout::new(vec![big_map_shape.clone(), sc0.clone(), sa0.clone(), sb0.clone()]));
    // Order 3: VARIABLES a, big_map, b, c (1..4 shifted range)
    let (sa1, sb1, sc1) = narrow_for(1, 4);
    let l3 = Arc::new(Layout::new(vec![sa1, big_map_shape, sb1, sc1]));

    assert_eq!(l1.words, 1, "a, b, c (7 bits) and big_map (8 bits) share packed word 0");
    assert_eq!(l2.words, l1.words, "declaration order must not increase packed layout width");
    assert_eq!(l3.words, l1.words, "1..4 vs 0..3 range must pack identically");

    let s1 = check_all_backends(&make_spec("VARIABLES a, b, big_map, c", 0, 3), cfg, l1);
    let s2 = check_all_backends(&make_spec("VARIABLES big_map, c, a, b", 0, 3), cfg, l2);
    let s3 = check_all_backends(&make_spec("VARIABLES a, big_map, b, c", 1, 4), cfg, l3);
    assert_eq!(s1, s2, "variable declaration order must preserve exact state counts");
    assert_eq!(s1, s3, "0..3 vs 1..4 integer range shift must preserve exact state counts");
    assert!(s1.0 > 10);
}

#[test]
fn closure_executor_clears_stale_packed_padding_across_equal_width_layouts() {
    use tlx_compile::exec::fast;
    use tlx_compile::lower::Lowerer;
    use tlx_compile::types::Typing;

    // 1. Pollute thread-local BUFS, spare_s1 (ENABLED), and COMPOSITION_BUFS with a
    //    1-word standalone Bool layout whose emitted state is `[1u64]` (bit 0 set).
    let src1 = r#"---- MODULE SingleBool ----
VARIABLE x
Init == x = TRUE
Step == x' = TRUE
Next == (ENABLED Step /\ (Step \cdot Step))
====
"#;
    let m1 = load(src1, "INIT Init\nNEXT Next\n");
    let l1 = Arc::new(Layout::new(vec![Shape::Bool]));
    assert_eq!(l1.words, 1);
    let mut lw1 = Lowerer::with_typing(&m1.ip, Typing::new(l1.clone()));
    let init1 = lw1.lower_init(m1.init_expr()).unwrap();
    let act1 = lw1.lower_action(&m1.actions()[0]).unwrap();
    let t1 = lw1.into_typing();
    let p1 = fast::Program::new(&t1);
    let f_init1 = p1.init(&t1, &init1).unwrap();
    let f_act1 = p1.action(&t1, &act1).unwrap();

    let mut emitted1 = Vec::new();
    fast::run_init_words(&fast::Run::words(&m1.ip, &t1, &p1, 0), &f_init1, &mut |w| {
        emitted1.push(w.to_vec());
        Ok(true)
    })
    .unwrap();
    assert_eq!(emitted1, vec![vec![1u64]]);

    let mut act_emitted1 = Vec::new();
    // SAFETY: valid words emitted above for the matching layout.
    unsafe {
        fast::run_action_words(&fast::Run::words(&m1.ip, &t1, &p1, 1), &f_act1, &emitted1[0], &mut |w| {
            act_emitted1.push(w.to_vec());
            Ok(true)
        })
        .unwrap();
    }
    assert_eq!(act_emitted1, vec![vec![1u64]]);

    // 2. Immediately run a 2-Bool packed layout (also 1 word, bits 63 and 62) on the
    //    same thread via Init, ENABLED, and action composition: bit 0 (stale padding)
    //    must be zeroed so emitted words match `Layout::encode_state` and validate cleanly.
    let src2 = r#"---- MODULE TwoBools ----
VARIABLES a, b
Init == a = FALSE /\ b = FALSE
Step == a' = FALSE /\ b' = FALSE
Next == (ENABLED Step /\ (Step \cdot Step))
====
"#;
    let m2 = load(src2, "INIT Init\nNEXT Next\n");
    let l2 = Arc::new(Layout::new(vec![Shape::Bool, Shape::Bool]));
    assert_eq!(l2.words, 1);
    assert_eq!(l2.bit_words().len(), 1);
    let mut want = vec![0u64; l2.words];
    l2.encode_state(&[Value::FALSE, Value::FALSE], &mut want).unwrap();
    assert_eq!(want, vec![0u64]);

    let mut lw2 = Lowerer::with_typing(&m2.ip, Typing::new(l2.clone()));
    let init2 = lw2.lower_init(m2.init_expr()).unwrap();
    let act2 = lw2.lower_action(&m2.actions()[0]).unwrap();
    let t2 = lw2.into_typing();
    let p2 = fast::Program::new(&t2);
    let f_init2 = p2.init(&t2, &init2).unwrap();
    let f_act2 = p2.action(&t2, &act2).unwrap();

    let mut emitted2 = Vec::new();
    fast::run_init_words(&fast::Run::words(&m2.ip, &t2, &p2, 0), &f_init2, &mut |w| {
        emitted2.push(w.to_vec());
        Ok(true)
    })
    .unwrap();
    assert_eq!(emitted2, vec![want.clone()], "reused BUFS s1 leaked stale padding into Init");
    l2.validate_canonical_words(&emitted2[0]).unwrap();

    let mut act_emitted2 = Vec::new();
    // SAFETY: valid words emitted above for the matching layout.
    unsafe {
        fast::run_action_words(&fast::Run::words(&m2.ip, &t2, &p2, 1), &f_act2, &emitted2[0], &mut |w| {
            act_emitted2.push(w.to_vec());
            Ok(true)
        })
        .unwrap();
    }
    assert_eq!(act_emitted2, vec![want], "reused COMPOSITION_BUFS / ENABLED s1 leaked stale padding");
    l2.validate_canonical_words(&act_emitted2[0]).unwrap();
}
