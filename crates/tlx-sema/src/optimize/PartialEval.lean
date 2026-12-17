/- Error-monadic partial evaluator and quotient preservation for `EquivRule`
(`EquivSymCertificate.lean`).

Models runtime errors and diverging recursion explicitly via `Option` (`none` =
error or non-termination, `some v` = normal value / truth value), with exact
unbounded step-indexed classical limits for `iterRec` and `letRec`, exact
key-free scan order for `chooseKeyFree` and key-free quantifiers, and
strict error propagation. Proves that `PartialModel` preserves reachability,
safety, counterexamples, deadlocks, constrained checks, and reachable runtime
errors under the full orbit quotient. -/
set_option autoImplicit false
namespace TlxOptimization.EquivRule
noncomputable section
open TlxOptimization

structure PartialAtomOps (A : Type) extends AtomOps A where
  atomOpP : Nat → List A → Option A
  atomSetOpP : Nat → List A → Option (List A)
  atomSetAggP : Nat → (A → Prop) → Option A
  atomRelP : Nat → List A → Option Bool
  chooseAtomP : (A → Prop) → (A → Option Bool) → Option A
  chooseKeyFreeP : (RawVal Empty A → Prop) → (RawVal Empty A → Option Bool) → Option (RawVal Empty A)
  scanAllKeyFree : (RawVal Empty A → Prop) → (RawVal Empty A → Option Bool) → Option Bool
  scanSomeKeyFree : (RawVal Empty A → Prop) → (RawVal Empty A → Option Bool) → Option Bool
  scanAllActionKeyFree : (RawVal Empty A → Prop) → (RawVal Empty A → Bool × Bool) → Bool × Bool

def checkVal {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (v : Val sizes A) : Option (Val sizes A) :=
  @ite _ (v = Val.err) (Classical.propDecidable _) none (some v)

private theorem renameVal_eq_err_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (v : Val sizes A) :
    renameVal p v = Val.err ↔ v = Val.err := by
  have h : renameVal p (Val.err (sizes := sizes) (A := A)) = Val.err := rfl
  rw [← h]
  exact renameVal_injective p

theorem checkVal_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (v : Val sizes A) :
    checkVal (renameVal p v) = (checkVal v).map (renameVal p) := by
  unfold checkVal
  rw [propext (renameVal_eq_err_iff p v)]
  split <;> rfl

private theorem optBind_map_eq {α β γ : Type} (r : α → β) (o : Option α)
    (f : α → Option γ) (g : β → Option γ) (h : ∀ x, g (r x) = f x) : (o.map r).bind g = o.bind f := by
  cases o; rfl; exact h _

private theorem optBind_map_val {α β γ δ : Type} (r1 : α → β) (r2 : γ → δ) (o : Option α)
    (f : α → Option γ) (g : β → Option δ) (h : ∀ x, g (r1 x) = (f x).map r2) : (o.map r1).bind g = (o.bind f).map r2 := by
  cases o; rfl; exact h _

private theorem optMap_map_eq {α β γ : Type} (r : α → β) (o : Option α)
    (f : α → γ) (g : β → γ) (h : ∀ x, g (r x) = f x) : (o.map r).map g = o.map f := by
  cases o; rfl; exact congrArg some (h _)

private theorem optMap_map_val {α β γ δ : Type} (r1 : α → β) (r2 : γ → δ) (o : Option α)
    (f : α → γ) (g : β → δ) (h : ∀ x, g (r1 x) = r2 (f x)) : (o.map r1).map g = (o.map f).map r2 := by
  cases o; rfl; exact congrArg some (h _)

private theorem getD_map_err {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (o : Option (Val sizes A)) :
    (o.map (renameVal p)).getD Val.err = renameVal p (o.getD Val.err) := by
  cases o <;> rfl

private theorem exists_mem_isNone_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (s : Val sizes A) (f f' : Val sizes A → Bool)
    (hf : ∀ v, f' (renameVal p v) = f v) :
    (∃ v, Val.mem v (renameVal p s) ∧ f' v = true) ↔ (∃ v, Val.mem v s ∧ f v = true) := by
  constructor
  · rintro ⟨v, hm, hfv⟩
    refine ⟨renameVal p.inverse v, (Val.mem_rename p _ s).mp (by rwa [renameVal_right]), ?_⟩
    have := hf (renameVal p.inverse v); rw [renameVal_right] at this; exact this.symm.trans hfv
  · rintro ⟨v, hm, hfv⟩
    exact ⟨renameVal p v, (Val.mem_rename p v s).mpr hm, (hf v).trans hfv⟩

private def seqElems_selectP {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (pred : Val sizes A → Option Bool) : List (Val sizes A) → Option (List (Val sizes A))
  | [] => some []
  | x :: xs =>
      match pred x with
      | none => none
      | some true => (seqElems_selectP pred xs).map (x :: ·)
      | some false => seqElems_selectP pred xs

private theorem seqElems_selectP_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (pred pred' : Val sizes A → Option Bool)
    (hpred : ∀ v, pred' (renameVal p v) = pred v) :
    ∀ xs : List (Val sizes A),
      seqElems_selectP pred' (xs.map (renameVal p)) =
        (seqElems_selectP pred xs).map (List.map (renameVal p))
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, seqElems_selectP, hpred x]
    cases pred x with
    | none => rfl
    | some b =>
      cases b with
      | false => exact seqElems_selectP_rename p pred pred' hpred xs
      | true =>
        rw [seqElems_selectP_rename p pred pred' hpred xs]
        cases seqElems_selectP pred xs <;> rfl

private def seqIndicesPAux {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A] :
    Nat → Nat → List (Val sizes A)
  | _, 0 => []
  | i, n + 1 => Val.atom (HasNatAtom.natAtom i) :: seqIndicesPAux (i + 1) n

private theorem seqIndicesPAux_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) :
    ∀ (i n : Nat),
      (seqIndicesPAux (sizes := sizes) (A := A) i n).map (renameVal p) =
        seqIndicesPAux (sizes := sizes) (A := A) i n
  | _, 0 => rfl
  | i, n + 1 => congrArg (List.cons _) (seqIndicesPAux_rename p (i + 1) n)

private def foldlP {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (step : Val sizes A → Val sizes A → Option (Val sizes A)) :
    List (Val sizes A) → Val sizes A → Option (Val sizes A)
  | [], acc => some acc
  | x :: xs, acc => (step x acc).bind (foldlP step xs)

private def foldrP {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (step : Val sizes A → Val sizes A → Option (Val sizes A)) :
    List (Val sizes A) → Val sizes A → Option (Val sizes A)
  | [], base => some base
  | x :: xs, base => (foldrP step xs base).bind (step x)

private theorem foldlP_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (step step' : Val sizes A → Val sizes A → Option (Val sizes A))
    (hstep : ∀ x acc, step' (renameVal p x) (renameVal p acc) = (step x acc).map (renameVal p)) :
    ∀ (xs : List (Val sizes A)) (acc : Val sizes A),
      foldlP step' (xs.map (renameVal p)) (renameVal p acc) = (foldlP step xs acc).map (renameVal p)
  | [], _ => rfl
  | x :: xs, acc => by
    simp only [List.map_cons, foldlP, hstep x acc]
    exact optBind_map_val (renameVal p) (renameVal p) (step x acc) (foldlP step xs)
      (foldlP step' (xs.map (renameVal p))) (foldlP_rename p step step' hstep xs)

private theorem foldrP_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (step step' : Val sizes A → Val sizes A → Option (Val sizes A))
    (hstep : ∀ x acc, step' (renameVal p x) (renameVal p acc) = (step x acc).map (renameVal p)) :
    ∀ (xs : List (Val sizes A)) (base : Val sizes A),
      foldrP step' (xs.map (renameVal p)) (renameVal p base) = (foldrP step xs base).map (renameVal p)
  | [], _ => rfl
  | x :: xs, base => by
    simp only [List.map_cons, foldrP, foldrP_rename p step step' hstep xs base]
    exact optBind_map_val (renameVal p) (renameVal p) (foldrP step xs base) (step x)
      (step' (renameVal p x)) (hstep x)

def evalFixSetP {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (step : Val sizes A → Option (Val sizes A)) : Nat → Val sizes A → Option (Val sizes A)
  | 0, acc => some acc
  | n + 1, acc => (step acc).bind fun s => (checkVal (Val.cup acc s)).bind (evalFixSetP step n)

theorem evalFixSetP_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (step step' : Val sizes A → Option (Val sizes A))
    (hstep : ∀ v, step' (renameVal p v) = (step v).map (renameVal p)) :
    ∀ (n : Nat) (acc : Val sizes A),
      evalFixSetP step' n (renameVal p acc) = (evalFixSetP step n acc).map (renameVal p)
  | 0, _ => rfl
  | n + 1, acc => by
    simp only [evalFixSetP, hstep acc]
    refine optBind_map_val (renameVal p) (renameVal p) (step acc) _ _ (fun s => ?_)
    rw [Val.cup_rename, checkVal_rename]
    exact optBind_map_val (renameVal p) (renameVal p) (checkVal (Val.cup acc s))
      (evalFixSetP step n) (evalFixSetP step' n) (evalFixSetP_rename p step step' hstep n)

def evalIterRecPStep {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (cond : Val sizes A → Option Bool)
    (step base : Val sizes A → Option (Val sizes A)) :
    Nat → Val sizes A → Option (Option (Val sizes A))
  | 0, _ => none
  | n + 1, x =>
      match cond x with
      | none => some none
      | some true =>
          match step x with
          | none => some none
          | some x' => evalIterRecPStep cond step base n x'
      | some false => some (base x)

theorem evalIterRecPStep_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes)
    (cond cond' : Val sizes A → Option Bool) (hcond : ∀ v, cond' (renameVal p v) = cond v)
    (step step' : Val sizes A → Option (Val sizes A)) (hstep : ∀ v, step' (renameVal p v) = (step v).map (renameVal p))
    (base base' : Val sizes A → Option (Val sizes A)) (hbase : ∀ v, base' (renameVal p v) = (base v).map (renameVal p)) :
    ∀ (n : Nat) (x : Val sizes A),
      evalIterRecPStep cond' step' base' n (renameVal p x) =
        (evalIterRecPStep cond step base n x).map (Option.map (renameVal p))
  | 0, _ => rfl
  | n + 1, x => by
    simp only [evalIterRecPStep, hcond x]
    cases cond x with
    | none => rfl
    | some b =>
      cases b with
      | false =>
        simp only [hbase x, Option.map_some]
      | true =>
        simp only [hstep x]
        cases step x with
        | none => rfl
        | some x' =>
          simp only [Option.map_some]
          exact evalIterRecPStep_rename p cond cond' hcond step step' hstep base base' hbase n x'

def evalIterRecP {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (cond : Val sizes A → Option Bool)
    (step base : Val sizes A → Option (Val sizes A))
    (init : Val sizes A) : Option (Val sizes A) :=
  @dite _ (∃ n, (evalIterRecPStep cond step base n init).isSome = true) (Classical.propDecidable _)
    (fun h => (evalIterRecPStep cond step base (Classical.choose h) init).getD none)
    (fun _ => none)

private theorem choose_congr {α : Type} {P Q : α → Prop} (hPQ : P = Q) (hP : ∃ x, P x) (hQ : ∃ x, Q x) :
    Classical.choose hP = Classical.choose hQ := by
  subst hPQ; rfl

theorem evalIterRecP_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes)
    (cond cond' : Val sizes A → Option Bool) (hcond : ∀ v, cond' (renameVal p v) = cond v)
    (step step' : Val sizes A → Option (Val sizes A)) (hstep : ∀ v, step' (renameVal p v) = (step v).map (renameVal p))
    (base base' : Val sizes A → Option (Val sizes A)) (hbase : ∀ v, base' (renameVal p v) = (base v).map (renameVal p))
    (init : Val sizes A) :
    evalIterRecP cond' step' base' (renameVal p init) =
      (evalIterRecP cond step base init).map (renameVal p) := by
  have hst := fun n => evalIterRecPStep_rename p cond cond' hcond step step' hstep base base' hbase n init
  have hP : (fun n => (evalIterRecPStep cond' step' base' n (renameVal p init)).isSome = true) =
      (fun n => (evalIterRecPStep cond step base n init).isSome = true) := by
    funext n
    rw [hst n]
    cases evalIterRecPStep cond step base n init <;> rfl
  unfold evalIterRecP
  by_cases h : ∃ n, (evalIterRecPStep cond step base n init).isSome = true
  · have h' : ∃ n, (evalIterRecPStep cond' step' base' n (renameVal p init)).isSome = true := hP.symm ▸ h
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h), choose_congr hP h' h, hst]
    cases evalIterRecPStep cond step base (Classical.choose h) init <;> rfl
  · have h' : ¬ ∃ n, (evalIterRecPStep cond' step' base' n (renameVal p init)).isSome = true := hP.symm ▸ h
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h)]
    rfl

def evalRecLoopPStep {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (body : (Val sizes A → Option (Val sizes A)) → Val sizes A → Option (Val sizes A)) :
    Nat → Val sizes A → Option (Val sizes A)
  | 0, _ => none
  | n + 1, x => body (evalRecLoopPStep body n) x

theorem evalRecLoopPStep_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes)
    (body body' : (Val sizes A → Option (Val sizes A)) → Val sizes A → Option (Val sizes A))
    (hbody : ∀ f f', (∀ v, f' (renameVal p v) = (f v).map (renameVal p)) →
      ∀ v, body' f' (renameVal p v) = (body f v).map (renameVal p)) :
    ∀ (n : Nat) (x : Val sizes A),
      evalRecLoopPStep body' n (renameVal p x) = (evalRecLoopPStep body n x).map (renameVal p)
  | 0, _ => rfl
  | n + 1, x => hbody _ _ (evalRecLoopPStep_rename p body body' hbody n) x

def evalRecLoopP {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (body : (Val sizes A → Option (Val sizes A)) → Val sizes A → Option (Val sizes A))
    (init : Val sizes A) : Option (Val sizes A) :=
  @dite _ (∃ n, (evalRecLoopPStep body n init).isSome) (Classical.propDecidable _)
    (fun h => evalRecLoopPStep body (Classical.choose h) init)
    (fun _ => none)

theorem evalRecLoopP_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes)
    (body body' : (Val sizes A → Option (Val sizes A)) → Val sizes A → Option (Val sizes A))
    (hbody : ∀ f f', (∀ v, f' (renameVal p v) = (f v).map (renameVal p)) →
      ∀ v, body' f' (renameVal p v) = (body f v).map (renameVal p))
    (init : Val sizes A) :
    evalRecLoopP body' (renameVal p init) = (evalRecLoopP body init).map (renameVal p) := by
  have hst := fun n => evalRecLoopPStep_rename p body body' hbody n init
  have hP : (fun n => (evalRecLoopPStep body' n (renameVal p init)).isSome = true) =
      (fun n => (evalRecLoopPStep body n init).isSome = true) := by
    funext n
    rw [hst n]
    cases evalRecLoopPStep body n init <;> rfl
  unfold evalRecLoopP
  by_cases h : ∃ n, (evalRecLoopPStep body n init).isSome = true
  · have h' : ∃ n, (evalRecLoopPStep body' n (renameVal p init)).isSome = true := hP.symm ▸ h
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h), choose_congr hP h' h, hst]
  · have h' : ¬ ∃ n, (evalRecLoopPStep body' n (renameVal p init)).isSome = true := hP.symm ▸ h
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h)]
    rfl

abbrev renamePred {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (P : Val sizes A → Prop) : Val sizes A → Prop :=
  fun v => P (renameVal p.inverse v)

private def predListMatch {α : Type} : List (α → Prop) → List α → Prop
  | [], [] => True
  | P :: Ps, x :: xs => P x ∧ predListMatch Ps xs
  | _, _ => False

theorem isKeyFreePred_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (D : Val sizes A → Prop) :
    (∀ v, D (renameVal p.inverse v) → ∃ r, v = liftKeyFree r) ↔
      (∀ v, D v → ∃ r, v = liftKeyFree r) := by
  constructor
  · intro h v hv
    have hv' : D (renameVal p.inverse (renameVal p v)) := by rwa [renameVal_inverse]
    rcases h (renameVal p v) hv' with ⟨r, hr⟩
    have hvr := congrArg (renameVal p.inverse) hr
    rw [renameVal_inverse, liftKeyFree_rename] at hvr
    exact ⟨r, hvr⟩
  · intro h v hv
    rcases h (renameVal p.inverse v) hv with ⟨r, hr⟩
    have hvr := congrArg (renameVal p) hr
    rw [renameVal_right, liftKeyFree_rename] at hvr
    exact ⟨r, hvr⟩

def Val.subseqP {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (intOf : A → Option Int) (s lo hi : Val sizes A) : Option (Val sizes A) :=
  match Val.seqElems s, Val.asAtom lo, Val.asAtom hi with
  | some xs, some al, some ah =>
    match intOf al, intOf ah with
    | some m, some n =>
      if m > n then some (Val.seq [])
      else if 1 ≤ m ∧ m ≤ (xs.length : Int) ∧ 1 ≤ n ∧ n ≤ (xs.length : Int) then
        some (Val.seq (sliceList xs m n))
      else none
    | _, _ => none
  | _, _, _ => none

theorem Val.subseqP_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (intOf : A → Option Int) (s lo hi : Val sizes A) :
    Val.subseqP intOf (renameVal p s) (renameVal p lo) (renameVal p hi) =
      (Val.subseqP intOf s lo hi).map (renameVal p) := by
  unfold Val.subseqP
  rw [Val.seqElems_rename, Val.asAtom_rename, Val.asAtom_rename]
  cases Val.seqElems s <;> cases Val.asAtom lo <;> cases Val.asAtom hi <;> simp only [Option.map_some, Option.map_none]
  rename_i xs al ah
  cases intOf al <;> cases intOf ah <;> simp only [Option.map_none]
  rename_i m n
  simp only [List.length_map]
  split
  · simp only [Option.map_some]; exact congrArg some (Val.rename_seq p ([] : List (Val sizes A))).symm
  · split
    · simp only [Option.map_some, sliceList_map]; exact congrArg some (Val.rename_seq p (sliceList xs m n)).symm
    · rfl

mutual
def evalExprPRec {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (recFn : Val sizes A → Option (Val sizes A)) (env : Env sizes A) :
    Expr d V → Option (Val sizes A)
  | .err => none
  | .atom id => some (Val.atom (ops.atomVal id))
  | .var v => some (s v)
  | .primeVar v => some (t v)
  | .localVar idx => some (env idx)
  | .groupSet mask => some (Val.groupSet mask)
  | .seqLit elems => (evalExprListPRec ops s t recFn env elems).map Val.seq
  | .setEnum elems => (evalExprListPRec ops s t recFn env elems).map Val.set
  | .recLit fields => (evalRecPairsPRec ops s t recFn env fields).map Val.fn
  | .colonGt k v =>
      (evalExprPRec ops s t recFn env k).bind fun kv =>
      (evalExprPRec ops s t recFn env v).map fun vv => Val.fn [(kv, vv)]
  | .atAt f g =>
      (evalExprPRec ops s t recFn env f).bind fun fv =>
      (evalExprPRec ops s t recFn env g).bind fun gv =>
      checkVal (Val.merge fv gv)
  | .fnApp f arg =>
      (evalExprPRec ops s t recFn env f).bind fun fv =>
      (evalExprPRec ops s t recFn env arg).bind fun av =>
      checkVal (Val.apply fv av)
  | .domain f => (evalExprPRec ops s t recFn env f).bind fun fv => checkVal (Val.domain fv)
  | .except base key rhs =>
      (evalExprPRec ops s t recFn env base).bind fun bv =>
      (evalExprPRec ops s t recFn env key).bind fun kv =>
      @ite _ (Val.isFn bv) (Classical.propDecidable _)
        (match Val.fnLookup bv kv with
         | some old =>
             (evalExprPRec ops s t recFn (push env old) rhs).bind fun rv =>
             checkVal (Val.update bv kv rv)
         | none => some bv)
        none
  | .fnConstruct dom body =>
      (evalExprPRec ops s t recFn env dom).bind fun dv =>
      @ite _ (∃ v, Val.mem v dv ∧ (evalExprPRec ops s t recFn (push env v) body).isNone)
        (Classical.propDecidable _) none
        (checkVal (Val.fnConstruct dv (fun v => (evalExprPRec ops s t recFn (push env v) body).getD Val.err)))
  | .setFilter dom pred =>
      (evalExprPRec ops s t recFn env dom).bind fun dv =>
      @ite _ (∃ v, Val.mem v dv ∧ (evalFormPRec ops s t recFn (push env v) pred).isNone)
        (Classical.propDecidable _) none
        (checkVal (Val.setFilter dv (fun v => evalFormPRec ops s t recFn (push env v) pred = some true)))
  | .setMap dom body =>
      (evalExprPRec ops s t recFn env dom).bind fun dv =>
      @ite _ (∃ v, Val.mem v dv ∧ (evalExprPRec ops s t recFn (push env v) body).isNone)
        (Classical.propDecidable _) none
        (checkVal (Val.setMap dv (fun v => (evalExprPRec ops s t recFn (push env v) body).getD Val.err)))
  | .cup a b =>
      (evalExprPRec ops s t recFn env a).bind fun av =>
      (evalExprPRec ops s t recFn env b).bind fun bv => checkVal (Val.cup av bv)
  | .cap a b =>
      (evalExprPRec ops s t recFn env a).bind fun av =>
      (evalExprPRec ops s t recFn env b).bind fun bv => checkVal (Val.cap av bv)
  | .setMinus a b =>
      (evalExprPRec ops s t recFn env a).bind fun av =>
      (evalExprPRec ops s t recFn env b).bind fun bv => checkVal (Val.setMinus av bv)
  | .union x => (evalExprPRec ops s t recFn env x).bind fun xv => checkVal (Val.union xv)
  | .powerset x => (evalExprPRec ops s t recFn env x).bind fun xv => checkVal (Val.powerset xv)
  | .cartesian sets => (evalExprListPRec ops s t recFn env sets).bind fun xs => checkVal (cartSet xs)
  | .fnSet dom ran =>
      (evalExprPRec ops s t recFn env dom).bind fun dv =>
      (evalExprPRec ops s t recFn env ran).bind fun rv => checkVal (Val.fnSet dv rv)
  | .recSet fields => (evalRecSetPairsPRec ops s t recFn env fields).bind fun fs => checkVal (Val.recSet fs)
  | .card x =>
      (evalExprPRec ops s t recFn env x).bind fun xv =>
      match Val.card xv with
      | some n => some (Val.atom (HasNatAtom.natAtom n))
      | none => none
  | .len x => (evalExprPRec ops s t recFn env x).bind fun xv => checkVal (Val.len xv)
  | .head x => (evalExprPRec ops s t recFn env x).bind fun xv => checkVal (Val.head xv)
  | .tail x => (evalExprPRec ops s t recFn env x).bind fun xv => checkVal (Val.tail xv)
  | .append x elem =>
      (evalExprPRec ops s t recFn env x).bind fun xv =>
      (evalExprPRec ops s t recFn env elem).bind fun ev => checkVal (Val.append xv ev)
  | .concat a b =>
      (evalExprPRec ops s t recFn env a).bind fun av =>
      (evalExprPRec ops s t recFn env b).bind fun bv => checkVal (Val.concat av bv)
  | .subseq x lo hi =>
      (evalExprPRec ops s t recFn env x).bind fun xv =>
      (evalExprPRec ops s t recFn env lo).bind fun lv =>
      (evalExprPRec ops s t recFn env hi).bind fun hv => Val.subseqP ops.intOf xv lv hv
  | .selectSeq x pred =>
      (evalExprPRec ops s t recFn env x).bind fun xv =>
      match Val.seqElems xv with
      | some xs => (seqElems_selectP (fun v => evalFormPRec ops s t recFn (push env v) pred) xs).map Val.seq
      | none => none
  | .foldSeq right onDomain seq base step =>
      (evalExprPRec ops s t recFn env seq).bind fun sv =>
      (evalExprPRec ops s t recFn env base).bind fun bv =>
      match Val.seqElems sv with
      | some xs =>
          let items := if onDomain then seqIndicesPAux 1 xs.length else xs
          let stepFn := fun x acc => evalExprPRec ops s t recFn (push (push env acc) x) step
          if right then foldrP stepFn items bv else foldlP stepFn items bv
      | none => none
  | .foldSetAC op dom base elem =>
      (evalExprPRec ops s t recFn env dom).bind fun dv =>
      (evalExprPRec ops s t recFn env base).bind fun bv =>
      @ite _ (∃ v, Val.mem v dv ∧ (evalExprPRec ops s t recFn (push env v) elem).isNone)
        (Classical.propDecidable _) none
        (checkVal (Val.foldSetAC ops.toAtomOps op dv bv (fun v => (evalExprPRec ops s t recFn (push env v) elem).getD Val.err)))
  | .copiesIn elem bag =>
      (evalExprPRec ops s t recFn env elem).bind fun ev =>
      (evalExprPRec ops s t recFn env bag).bind fun bv => checkVal (Val.copiesIn ops.toAtomOps ev bv)
  | .bagCup b1 b2 =>
      (evalExprPRec ops s t recFn env b1).bind fun v1 =>
      (evalExprPRec ops s t recFn env b2).bind fun v2 => checkVal (Val.bagCup ops.toAtomOps v1 v2)
  | .bagDiff b1 b2 =>
      (evalExprPRec ops s t recFn env b1).bind fun v1 =>
      (evalExprPRec ops s t recFn env b2).bind fun v2 => checkVal (Val.bagDiff ops.toAtomOps v1 v2)
  | .bagUnion x => (evalExprPRec ops s t recFn env x).bind fun xv => checkVal (Val.bagUnion ops.toAtomOps xv)
  | .bagCard b => (evalExprPRec ops s t recFn env b).bind fun bv => checkVal (Val.bagCard ops.toAtomOps bv)
  | .bagOfAll bag f =>
      (evalExprPRec ops s t recFn env bag).bind fun bv =>
      @ite _ (∃ v, Val.mem v (Val.domain bv) ∧ (evalExprPRec ops s t recFn (push env v) f).isNone)
        (Classical.propDecidable _) none
        (checkVal (Val.bagOfAll ops.toAtomOps (fun v => (evalExprPRec ops s t recFn (push env v) f).getD Val.err) bv))
  | .foldBag op bag base =>
      (evalExprPRec ops s t recFn env bag).bind fun bv =>
      (evalExprPRec ops s t recFn env base).bind fun bsv => checkVal (Val.foldBag ops.toAtomOps op bv bsv)
  | .ite cond yes no =>
      match evalFormPRec ops s t recFn env cond with
      | none => none
      | some true => evalExprPRec ops s t recFn env yes
      | some false => evalExprPRec ops s t recFn env no
  | .letBind val body =>
      (evalExprPRec ops s t recFn env val).bind fun vv =>
      evalExprPRec ops s t recFn (push env vv) body
  | .ofForm f => (evalFormPRec ops s t recFn env f).map fun b => Val.atom (ops.boolAtom b)
  | .atomOp id args =>
      (evalExprListPRec ops s t recFn env args).bind fun vs =>
      (collectAtoms vs).bind fun as =>
      (ops.atomOpP id as).map Val.atom
  | .atomSetOp id args =>
      (evalExprListPRec ops s t recFn env args).bind fun vs =>
      (collectAtoms vs).bind fun as =>
      (ops.atomSetOpP id as).map fun rs => Val.set (rs.map Val.atom)
  | .atomSetAgg id x =>
      (evalExprPRec ops s t recFn env x).bind fun sv =>
      @ite _ (Val.allAtoms sv) (Classical.propDecidable _)
        ((ops.atomSetAggP id (fun a => Val.mem (Val.atom a) sv)).map Val.atom) none
  | .atomChoose dom pred =>
      (evalExprPRec ops s t recFn env dom).bind fun sv =>
      @ite _ (Val.allAtoms sv) (Classical.propDecidable _)
        ((ops.chooseAtomP (fun a => Val.mem (Val.atom a) sv)
          (fun a => evalFormPRec ops s t recFn (push env (Val.atom a)) pred)).map Val.atom)
        none
  | .chooseKeyFree dom pred =>
      (evalExprPRec ops s t recFn env dom).bind fun sv =>
      @ite _ (Val.allKeyFree sv) (Classical.propDecidable _)
        ((ops.chooseKeyFreeP (fun r => Val.mem (liftKeyFree r) sv)
          (fun r => evalFormPRec ops s t recFn (push env (liftKeyFree r)) pred)).map liftKeyFree)
        none
  | .fixSet bound init step =>
      (evalExprPRec ops s t recFn env init).bind fun iv =>
      evalFixSetP (fun v => evalExprPRec ops s t recFn (push env v) step) bound iv
  | .iterRec _ init cond step base =>
      (evalExprPRec ops s t recFn env init).bind fun iv =>
      evalIterRecP
        (fun v => evalFormPRec ops s t recFn (push env v) cond)
        (fun v => evalExprPRec ops s t recFn (push env v) step)
        (fun v => evalExprPRec ops s t recFn (push env v) base)
        iv
  | .letRec _ init body =>
      (evalExprPRec ops s t recFn env init).bind fun iv =>
      evalRecLoopP (fun f v => evalExprPRec ops s t f (push env v) body) iv
  | .recCall arg =>
      (evalExprPRec ops s t recFn env arg).bind recFn

def evalExprListPRec {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (recFn : Val sizes A → Option (Val sizes A)) (env : Env sizes A) :
    List (Expr d V) → Option (List (Val sizes A))
  | [] => some []
  | e :: es =>
      (evalExprPRec ops s t recFn env e).bind fun v =>
      (evalExprListPRec ops s t recFn env es).map (v :: ·)

def evalRecPairsPRec {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (recFn : Val sizes A → Option (Val sizes A)) (env : Env sizes A) :
    List (Nat × Expr d V) → Option (List (Val sizes A × Val sizes A))
  | [] => some []
  | (f, e) :: rest =>
      (evalExprPRec ops s t recFn env e).bind fun v =>
      (evalRecPairsPRec ops s t recFn env rest).map ((Val.atom (ops.atomVal f), v) :: ·)

def evalRecSetPairsPRec {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (recFn : Val sizes A → Option (Val sizes A)) (env : Env sizes A) :
    List (Nat × Expr d V) → Option (List (A × Val sizes A))
  | [] => some []
  | (f, e) :: rest =>
      (evalExprPRec ops s t recFn env e).bind fun v =>
      (evalRecSetPairsPRec ops s t recFn env rest).map ((ops.atomVal f, v) :: ·)

def evalFormPRec {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (recFn : Val sizes A → Option (Val sizes A)) (env : Env sizes A) :
    Form d V → Option Bool
  | .truth b => some b
  | .ofExpr e =>
      (evalExprPRec ops s t recFn env e).bind fun ev =>
      (Val.asAtom ev).map fun a => @decide (ops.isTrue a) (Classical.propDecidable _)
  | .eq a b =>
      (evalExprPRec ops s t recFn env a).bind fun av =>
      (evalExprPRec ops s t recFn env b).map fun bv => @decide (av = bv) (Classical.propDecidable _)
  | .mem elem set =>
      (evalExprPRec ops s t recFn env elem).bind fun ev =>
      (evalSetPredPRec ops s t recFn env set).map fun P => @decide (P ev) (Classical.propDecidable _)
  | .subsetEq sub sup =>
      (evalExprPRec ops s t recFn env sub).bind fun sv =>
      (evalSetPredPRec ops s t recFn env sup).bind fun P =>
      @ite _ (Val.isSet sv) (Classical.propDecidable _)
        (some (@decide (∀ v, Val.mem v sv → P v) (Classical.propDecidable _)))
        none
  | .isFiniteSet e =>
      (evalExprPRec ops s t recFn env e).map fun ev => @decide (Val.isFinite ev) (Classical.propDecidable _)
  | .isABag b =>
      (evalExprPRec ops s t recFn env b).map fun bv => @decide (Val.isABag ops.toAtomOps bv) (Classical.propDecidable _)
  | .bagIn elem bag =>
      (evalExprPRec ops s t recFn env elem).bind fun ev =>
      (evalExprPRec ops s t recFn env bag).map fun bv => @decide (Val.bagIn ops.toAtomOps ev bv) (Classical.propDecidable _)
  | .sqSubseteq b1 b2 =>
      (evalExprPRec ops s t recFn env b1).bind fun v1 =>
      (evalExprPRec ops s t recFn env b2).map fun v2 => @decide (Val.sqSubseteq ops.toAtomOps v1 v2) (Classical.propDecidable _)
  | .conj a b =>
      match evalFormPRec ops s t recFn env a with
      | none => none
      | some false => some false
      | some true => evalFormPRec ops s t recFn env b
  | .disj a b =>
      match evalFormPRec ops s t recFn env a with
      | none => none
      | some true => some true
      | some false => evalFormPRec ops s t recFn env b
  | .neg a => (evalFormPRec ops s t recFn env a).map (!·)
  | .impl a b =>
      match evalFormPRec ops s t recFn env a with
      | none => none
      | some false => some true
      | some true => evalFormPRec ops s t recFn env b
  | .iff a b =>
      (evalFormPRec ops s t recFn env a).bind fun ba =>
      (evalFormPRec ops s t recFn env b).map fun bb => ba == bb
  | .ite cond yes no =>
      match evalFormPRec ops s t recFn env cond with
      | none => none
      | some true => evalFormPRec ops s t recFn env yes
      | some false => evalFormPRec ops s t recFn env no
  | .letBind val body =>
      (evalExprPRec ops s t recFn env val).bind fun vv =>
      evalFormPRec ops s t recFn (push env vv) body
  | .all dom body =>
      (evalSetPredPRec ops s t recFn env dom).bind fun D =>
      @ite _ (∀ v, D v → ∃ r, v = liftKeyFree r) (Classical.propDecidable _)
        (ops.scanAllKeyFree (fun r => D (liftKeyFree r))
          (fun r => evalFormPRec ops s t recFn (push env (liftKeyFree r)) body))
        (@ite _ (∃ v, D v ∧ (evalFormPRec ops s t recFn (push env v) body).isNone) (Classical.propDecidable _)
          none
          (some (@decide (∀ v, D v → evalFormPRec ops s t recFn (push env v) body = some true) (Classical.propDecidable _))))
  | .some dom body =>
      (evalSetPredPRec ops s t recFn env dom).bind fun D =>
      @ite _ (∀ v, D v → ∃ r, v = liftKeyFree r) (Classical.propDecidable _)
        (ops.scanSomeKeyFree (fun r => D (liftKeyFree r))
          (fun r => evalFormPRec ops s t recFn (push env (liftKeyFree r)) body))
        (@ite _ (∃ v, D v ∧ (evalFormPRec ops s t recFn (push env v) body).isNone) (Classical.propDecidable _)
          none
          (some (@decide (∃ v, D v ∧ evalFormPRec ops s t recFn (push env v) body = some true) (Classical.propDecidable _))))
  | .atomRel id args =>
      (evalExprListPRec ops s t recFn env args).bind fun vs =>
      (collectAtoms vs).bind fun as => ops.atomRelP id as

def evalSetPredPRec {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (recFn : Val sizes A → Option (Val sizes A)) (env : Env sizes A) :
    SetPred d V → Option (Val sizes A → Prop)
  | .expr e =>
      (evalExprPRec ops s t recFn env e).bind fun sv =>
      @ite _ (Val.isSet sv) (Classical.propDecidable _) (some (fun v => Val.mem v sv)) none
  | .atomPred id =>
      some (fun v => match Val.asAtom v with | some a => ops.atomPred id a | none => False)
  | .group mask => some (fun v => Val.mem v (Val.groupSet mask))
  | .enum elems => (evalExprListPRec ops s t recFn env elems).map fun xs v => v ∈ xs
  | .cup a b =>
      (evalSetPredPRec ops s t recFn env a).bind fun Pa =>
      (evalSetPredPRec ops s t recFn env b).map fun Pb v => Pa v ∨ Pb v
  | .cap a b =>
      (evalSetPredPRec ops s t recFn env a).bind fun Pa =>
      (evalSetPredPRec ops s t recFn env b).map fun Pb v => Pa v ∧ Pb v
  | .diff a b =>
      (evalSetPredPRec ops s t recFn env a).bind fun Pa =>
      (evalSetPredPRec ops s t recFn env b).map fun Pb v => Pa v ∧ ¬ Pb v
  | .subset p =>
      (evalSetPredPRec ops s t recFn env p).map fun P v => Val.isSet v ∧ ∀ x, Val.mem x v → P x
  | .seq p =>
      (evalSetPredPRec ops s t recFn env p).map fun P v =>
        match Val.seqElems v with
        | some xs => ∀ x ∈ xs, P x
        | none => False
  | .times ps =>
      (evalSetPredListPRec ops s t recFn env ps).map fun Ps v =>
        match Val.seqElems v with
        | some xs => predListMatch Ps xs
        | none => False
  | .fnSet dom ran =>
      (evalSetPredPRec ops s t recFn env dom).bind fun Pd =>
      (evalSetPredPRec ops s t recFn env ran).map fun Pr v =>
        Val.isSingleValuedFn v ∧
        (∀ k, (∃ w, Val.mapsTo v k w) ↔ Pd k) ∧
        (∀ k w, Val.mapsTo v k w → Pr w)
  | .recSet fields =>
      (evalRecSetPredsPRec ops s t recFn env fields).map fun Fs v =>
        Val.isSingleValuedFn v ∧
        (∀ k w, Val.mapsTo v k w → ∃ f ∈ Fs, k = Val.atom (ops.atomVal f.1)) ∧
        ∀ f ∈ Fs, (∃ w, Val.mapsTo v (Val.atom (ops.atomVal f.1)) w) ∧
          (∀ w, Val.mapsTo v (Val.atom (ops.atomVal f.1)) w → f.2 w)
  | .filter dom pred =>
      (evalSetPredPRec ops s t recFn env dom).bind fun D =>
      @ite _ (∃ v, D v ∧ (evalFormPRec ops s t recFn (push env v) pred).isNone) (Classical.propDecidable _)
        none
        (some (fun v => D v ∧ evalFormPRec ops s t recFn (push env v) pred = some true))

def evalSetPredListPRec {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (recFn : Val sizes A → Option (Val sizes A)) (env : Env sizes A) :
    List (SetPred d V) → Option (List (Val sizes A → Prop))
  | [] => some []
  | p :: ps =>
      (evalSetPredPRec ops s t recFn env p).bind fun P =>
      (evalSetPredListPRec ops s t recFn env ps).map (P :: ·)

def evalRecSetPredsPRec {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (recFn : Val sizes A → Option (Val sizes A)) (env : Env sizes A) :
    List (Nat × SetPred d V) → Option (List (Nat × (Val sizes A → Prop)))
  | [] => some []
  | (f, sp) :: rest =>
      (evalSetPredPRec ops s t recFn env sp).bind fun P =>
      (evalRecSetPredsPRec ops s t recFn env rest).map ((f, P) :: ·)
end

def evalExprP {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (env : Env sizes A) (e : Expr d V) : Option (Val sizes A) :=
  evalExprPRec ops s t (fun _ => none) env e

def evalFormP {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (env : Env sizes A) (f : Form d V) : Option Bool :=
  evalFormPRec ops s t (fun _ => none) env f

def evalSetPredP {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (ops : PartialAtomOps A)
    (s t : State V sizes A) (env : Env sizes A) (sp : SetPred d V) : Option (Val sizes A → Prop) :=
  evalSetPredPRec ops s t (fun _ => none) env sp

private theorem forall2_rename {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) :
    ∀ (Ps : List (Val sizes A → Prop)) (xs : List (Val sizes A)),
      predListMatch (Ps.map (renamePred p)) xs ↔
        predListMatch Ps (xs.map (renameVal p.inverse))
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | P :: Ps, x :: xs => by
    simp only [List.map_cons, predListMatch]
    exact and_congr Iff.rfl (forall2_rename p Ps xs)

private theorem checkVal_un_equiv {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (op : Val sizes A → Val sizes A)
    (hop : ∀ x, op (renameVal p x) = renameVal p (op x))
    {o1 o2 : Option (Val sizes A)} (ho : o1 = o2.map (renameVal p)) :
    o1.bind (fun x => checkVal (op x)) = (o2.bind (fun x => checkVal (op x))).map (renameVal p) := by
  rw [ho]; exact optBind_map_val (renameVal p) (renameVal p) o2 _ _ (fun x => by rw [hop x, checkVal_rename])

private theorem checkVal_bin_equiv {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (op : Val sizes A → Val sizes A → Val sizes A)
    (hop : ∀ x y, op (renameVal p x) (renameVal p y) = renameVal p (op x y))
    {a1 a2 b1 b2 : Option (Val sizes A)} (ha : a1 = a2.map (renameVal p)) (hb : b1 = b2.map (renameVal p)) :
    (a1.bind fun x => b1.bind fun y => checkVal (op x y)) =
      (a2.bind fun x => b2.bind fun y => checkVal (op x y)).map (renameVal p) := by
  rw [ha, hb]
  refine optBind_map_val (renameVal p) (renameVal p) a2 _ _ (fun x => ?_)
  exact optBind_map_val (renameVal p) (renameVal p) b2 _ _ (fun y => by rw [hop x y, checkVal_rename])

private theorem compVal_equiv {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (dv : Val sizes A)
    (build1 build2 : (Val sizes A → Val sizes A) → Val sizes A)
    (hbuild : ∀ f f', (∀ v, f' (renameVal p v) = renameVal p (f v)) → build2 f' = renameVal p (build1 f))
    (f f' : Val sizes A → Option (Val sizes A))
    (hf : ∀ v, f' (renameVal p v) = (f v).map (renameVal p)) :
    @ite _ (∃ v, Val.mem v (renameVal p dv) ∧ (f' v).isNone) (Classical.propDecidable _) none
      (checkVal (build2 (fun v => (f' v).getD Val.err))) =
    (@ite _ (∃ v, Val.mem v dv ∧ (f v).isNone) (Classical.propDecidable _) none
      (checkVal (build1 (fun v => (f v).getD Val.err)))).map (renameVal p) := by
  have hnone := exists_mem_isNone_rename p dv (fun v => (f v).isNone) (fun v => (f' v).isNone)
    (fun v => by rw [hf v]; cases f v <;> rfl)
  rw [propext hnone]
  split
  · rfl
  · rw [hbuild _ _ (fun v => by rw [hf v, getD_map_err]), checkVal_rename]

private theorem mapsTo_inv_iff {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (v k w : Val sizes A) :
    Val.mapsTo (renameVal p.inverse v) k w ↔ Val.mapsTo v (renameVal p k) (renameVal p w) := by
  have h := Val.mapsTo_rename p.inverse v (renameVal p k) (renameVal p w)
  rw [renameVal_inverse, renameVal_inverse] at h
  exact h

private theorem quantP_equiv {d : Nat} {sizes : Fin d → Nat} {A : Type} [HasNatAtom A]
    (p : GroupPerm sizes) (scan : (RawVal Empty A → Prop) → (RawVal Empty A → Option Bool) → Option Bool)
    (comb : (Val sizes A → Prop) → (Val sizes A → Option Bool) → Prop)
    (hcomb : ∀ (D : Val sizes A → Prop) (f f' : Val sizes A → Option Bool),
      (∀ v, f' (renameVal p v) = f v) → (comb (renamePred p D) f' ↔ comb D f))
    {d1 d2 : Option (Val sizes A → Prop)} (hd : d1 = d2.map (renamePred p))
    (f f' : Val sizes A → Option Bool) (hf : ∀ v, f' (renameVal p v) = f v) :
    (d1.bind fun D =>
      @ite _ (∀ v, D v → ∃ r, v = liftKeyFree r) (Classical.propDecidable _)
        (scan (fun r => D (liftKeyFree r)) (fun r => f' (liftKeyFree r)))
        (@ite _ (∃ v, D v ∧ (f' v).isNone) (Classical.propDecidable _) none
          (some (@decide (comb D f') (Classical.propDecidable _))))) =
    (d2.bind fun D =>
      @ite _ (∀ v, D v → ∃ r, v = liftKeyFree r) (Classical.propDecidable _)
        (scan (fun r => D (liftKeyFree r)) (fun r => f (liftKeyFree r)))
        (@ite _ (∃ v, D v ∧ (f v).isNone) (Classical.propDecidable _) none
          (some (@decide (comb D f) (Classical.propDecidable _))))) := by
  rw [hd]
  refine optBind_map_eq (renamePred p) d2 _ _ (fun D => ?_)
  rw [propext (isKeyFreePred_rename p D)]
  split
  · have hD : (fun r => renamePred p D (liftKeyFree r)) = (fun r => D (liftKeyFree r)) := by
      funext r; dsimp only [renamePred]; rw [liftKeyFree_rename]
    have hB : (fun r => f' (liftKeyFree r)) = (fun r => f (liftKeyFree r)) := by
      funext r; have := hf (liftKeyFree r); rwa [liftKeyFree_rename] at this
    rw [hD, hB]
  · have hnone : (∃ v, renamePred p D v ∧ (f' v).isNone = true) ↔ (∃ v, D v ∧ (f v).isNone = true) := by
      constructor
      · rintro ⟨v, hv, hn⟩
        refine ⟨renameVal p.inverse v, hv, ?_⟩
        have := hf (renameVal p.inverse v); rw [renameVal_right] at this; rwa [← this]
      · rintro ⟨v, hv, hn⟩
        exact ⟨renameVal p v, by dsimp only [renamePred]; rwa [renameVal_inverse], by rwa [hf v]⟩
    rw [propext hnone]
    split
    · rfl
    · exact congrArg (fun q => some (@decide q (Classical.propDecidable _))) (propext (hcomb D f f' hf))

mutual
theorem evalExprPRec_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A)
    (recFn recFn' : Val sizes A → Option (Val sizes A))
    (hrec : ∀ v, recFn' (renameVal p v) = (recFn v).map (renameVal p))
    (env : Env sizes A) :
    ∀ e : Expr d V,
      evalExprPRec ops (renameState p s) (renameState p t) recFn' (renameEnv p env) e =
        (evalExprPRec ops s t recFn env e).map (renameVal p)
  | .err => rfl
  | .atom _ => rfl
  | .var _ => rfl
  | .primeVar _ => rfl
  | .localVar _ => rfl
  | .groupSet mask => congrArg some (Val.groupSet_rename p mask).symm
  | .seqLit elems => by
    simp only [evalExprPRec, evalExprListPRec_equivariant p ops s t recFn recFn' hrec env elems]
    exact optMap_map_val (List.map (renameVal p)) (renameVal p) _ Val.seq Val.seq (fun xs => (Val.rename_seq p xs).symm)
  | .setEnum elems => by
    simp only [evalExprPRec, evalExprListPRec_equivariant p ops s t recFn recFn' hrec env elems]
    exact optMap_map_val (List.map (renameVal p)) (renameVal p) _ Val.set Val.set (fun xs => (Val.rename_set p xs).symm)
  | .recLit fields => by
    simp only [evalExprPRec, evalRecPairsPRec_equivariant p ops s t recFn recFn' hrec env fields]
    exact optMap_map_val _ (renameVal p) _ Val.fn Val.fn (fun ps => (Val.rename_fn p ps).symm)
  | .colonGt k v => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env k,
      evalExprPRec_equivariant p ops s t recFn recFn' hrec env v]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun kv => ?_)
    exact optMap_map_val (renameVal p) (renameVal p) _ _ _ (fun vv => (Val.rename_fn p [(kv, vv)]).symm)
  | .atAt f g => checkVal_bin_equiv p Val.merge (Val.merge_rename p)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env f) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env g)
  | .fnApp f arg => checkVal_bin_equiv p Val.apply (Val.apply_rename p)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env f) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env arg)
  | .domain f => checkVal_un_equiv p Val.domain (Val.domain_rename p) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env f)
  | .except base key rhs => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env base,
      evalExprPRec_equivariant p ops s t recFn recFn' hrec env key]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun bv => ?_)
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun kv => ?_)
    rw [propext (Val.isFn_rename p bv), Val.fnLookup_rename]
    split
    · cases Val.fnLookup bv kv with
      | none => rfl
      | some old =>
        simp only [Option.map_some]
        rw [← renameEnv_push, evalExprPRec_equivariant p ops s t recFn recFn' hrec (push env old) rhs]
        refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun rv => ?_)
        rw [Val.update_rename, checkVal_rename]
    · rfl
  | .fnConstruct dom body => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env dom]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun dv => ?_)
    exact compVal_equiv p dv (Val.fnConstruct dv) (Val.fnConstruct (renameVal p dv)) (Val.fnConstruct_rename p dv) _ _
      (fun v => by rw [← renameEnv_push]; exact evalExprPRec_equivariant p ops s t recFn recFn' hrec (push env v) body)
  | .setFilter dom pred => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env dom]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun dv => ?_)
    have hpred : ∀ v, evalFormPRec ops (renameState p s) (renameState p t) recFn' (push (renameEnv p env) (renameVal p v)) pred =
        evalFormPRec ops s t recFn (push env v) pred := by
      intro v; rw [← renameEnv_push]; exact evalFormPRec_equivariant p ops s t recFn recFn' hrec (push env v) pred
    have hnone := exists_mem_isNone_rename p dv (fun v => (evalFormPRec ops s t recFn (push env v) pred).isNone)
      (fun v => (evalFormPRec ops (renameState p s) (renameState p t) recFn' (push (renameEnv p env) v) pred).isNone)
      (fun v => by rw [hpred v])
    rw [propext hnone]; split
    · rfl
    · rw [Val.setFilter_rename p dv _ _ (fun v => by rw [hpred v]), checkVal_rename]
  | .setMap dom body => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env dom]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun dv => ?_)
    exact compVal_equiv p dv (Val.setMap dv) (Val.setMap (renameVal p dv)) (Val.setMap_rename p dv) _ _
      (fun v => by rw [← renameEnv_push]; exact evalExprPRec_equivariant p ops s t recFn recFn' hrec (push env v) body)
  | .cup a b => checkVal_bin_equiv p Val.cup (Val.cup_rename p)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env a) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env b)
  | .cap a b => checkVal_bin_equiv p Val.cap (Val.cap_rename p)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env a) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env b)
  | .setMinus a b => checkVal_bin_equiv p Val.setMinus (Val.setMinus_rename p)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env a) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env b)
  | .union x => checkVal_un_equiv p Val.union (Val.union_rename p) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env x)
  | .powerset x => checkVal_un_equiv p Val.powerset (Val.powerset_rename p) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env x)
  | .cartesian sets => by
    simp only [evalExprPRec, evalExprListPRec_equivariant p ops s t recFn recFn' hrec env sets]
    refine optBind_map_val (List.map (renameVal p)) (renameVal p) _ _ _ (fun xs => ?_)
    rw [cartSet_rename, checkVal_rename]
  | .fnSet dom ran => checkVal_bin_equiv p Val.fnSet (Val.fnSet_rename p)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env dom) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env ran)
  | .recSet fields => by
    simp only [evalExprPRec, evalRecSetPairsPRec_equivariant p ops s t recFn recFn' hrec env fields]
    refine optBind_map_val _ (renameVal p) _ _ _ (fun fs => ?_)
    rw [Val.recSet_rename, checkVal_rename]
  | .card x => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env x]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun xv => ?_)
    rw [Val.card_rename]
    cases Val.card xv <;> rfl
  | .len x => checkVal_un_equiv p Val.len (Val.len_rename p) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env x)
  | .head x => checkVal_un_equiv p Val.head (Val.head_rename p) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env x)
  | .tail x => checkVal_un_equiv p Val.tail (Val.tail_rename p) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env x)
  | .append x elem => checkVal_bin_equiv p Val.append (Val.append_rename p)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env x) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env elem)
  | .concat a b => checkVal_bin_equiv p Val.concat (Val.concat_rename p)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env a) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env b)
  | .subseq x lo hi => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env x,
      evalExprPRec_equivariant p ops s t recFn recFn' hrec env lo,
      evalExprPRec_equivariant p ops s t recFn recFn' hrec env hi]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun xv => ?_)
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun lv => ?_)
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun hv => ?_)
    exact Val.subseqP_rename p ops.intOf xv lv hv
  | .selectSeq x pred => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env x]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun xv => ?_)
    rw [Val.seqElems_rename]
    cases Val.seqElems xv with
    | none => rfl
    | some xs =>
      simp only [Option.map_some]
      rw [seqElems_selectP_rename p
        (fun v => evalFormPRec ops s t recFn (push env v) pred)
        (fun v => evalFormPRec ops (renameState p s) (renameState p t) recFn' (push (renameEnv p env) v) pred)
        (fun v => by rw [← renameEnv_push]; exact evalFormPRec_equivariant p ops s t recFn recFn' hrec (push env v) pred) xs]
      exact optMap_map_val (List.map (renameVal p)) (renameVal p) _ Val.seq Val.seq (fun ys => (Val.rename_seq p ys).symm)
  | .foldSeq right onDomain seq base step => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env seq,
      evalExprPRec_equivariant p ops s t recFn recFn' hrec env base]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun sv => ?_)
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun bv => ?_)
    rw [Val.seqElems_rename]
    cases Val.seqElems sv with
    | none => rfl
    | some xs =>
      simp only [Option.map_some, List.length_map]
      have hst : ∀ x acc,
          evalExprPRec ops (renameState p s) (renameState p t) recFn' (push (push (renameEnv p env) (renameVal p acc)) (renameVal p x)) step =
          (evalExprPRec ops s t recFn (push (push env acc) x) step).map (renameVal p) := by
        intro x acc
        rw [← renameEnv_push, ← renameEnv_push]
        exact evalExprPRec_equivariant p ops s t recFn recFn' hrec (push (push env acc) x) step
      cases onDomain with
      | false =>
        cases right with
        | false =>
          exact foldlP_rename p
            (fun x acc => evalExprPRec ops s t recFn (push (push env acc) x) step)
            (fun x acc => evalExprPRec ops (renameState p s) (renameState p t) recFn' (push (push (renameEnv p env) acc) x) step)
            hst xs bv
        | true =>
          exact foldrP_rename p
            (fun x acc => evalExprPRec ops s t recFn (push (push env acc) x) step)
            (fun x acc => evalExprPRec ops (renameState p s) (renameState p t) recFn' (push (push (renameEnv p env) acc) x) step)
            hst xs bv
      | true =>
        cases right with
        | false =>
          have h := foldlP_rename p
            (fun x acc => evalExprPRec ops s t recFn (push (push env acc) x) step)
            (fun x acc => evalExprPRec ops (renameState p s) (renameState p t) recFn' (push (push (renameEnv p env) acc) x) step)
            hst (seqIndicesPAux 1 xs.length) bv
          rwa [seqIndicesPAux_rename] at h
        | true =>
          have h := foldrP_rename p
            (fun x acc => evalExprPRec ops s t recFn (push (push env acc) x) step)
            (fun x acc => evalExprPRec ops (renameState p s) (renameState p t) recFn' (push (push (renameEnv p env) acc) x) step)
            hst (seqIndicesPAux 1 xs.length) bv
          rwa [seqIndicesPAux_rename] at h
  | .foldSetAC op dom base elem => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env dom,
      evalExprPRec_equivariant p ops s t recFn recFn' hrec env base]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun dv => ?_)
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun bv => ?_)
    exact compVal_equiv p dv (Val.foldSetAC ops.toAtomOps op dv bv) (Val.foldSetAC ops.toAtomOps op (renameVal p dv) (renameVal p bv))
      (Val.foldSetAC_rename p ops.toAtomOps op dv bv) _ _
      (fun v => by rw [← renameEnv_push]; exact evalExprPRec_equivariant p ops s t recFn recFn' hrec (push env v) elem)
  | .copiesIn elem bag => checkVal_bin_equiv p (Val.copiesIn ops.toAtomOps) (Val.copiesIn_rename p ops.toAtomOps)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env elem) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env bag)
  | .bagCup b1 b2 => checkVal_bin_equiv p (Val.bagCup ops.toAtomOps) (Val.bagCup_rename p ops.toAtomOps)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env b1) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env b2)
  | .bagDiff b1 b2 => checkVal_bin_equiv p (Val.bagDiff ops.toAtomOps) (Val.bagDiff_rename p ops.toAtomOps)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env b1) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env b2)
  | .bagUnion x => checkVal_un_equiv p (Val.bagUnion ops.toAtomOps) (Val.bagUnion_rename p ops.toAtomOps)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env x)
  | .bagCard b => checkVal_un_equiv p (Val.bagCard ops.toAtomOps) (Val.bagCard_rename p ops.toAtomOps)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env b)
  | .bagOfAll bag f => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env bag]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun bv => ?_)
    rw [Val.domain_rename]
    exact compVal_equiv p (Val.domain bv) (fun g => Val.bagOfAll ops.toAtomOps g bv)
      (fun g => Val.bagOfAll ops.toAtomOps g (renameVal p bv))
      (fun g g' hg => Val.bagOfAll_rename p ops.toAtomOps g g' hg bv) _ _
      (fun v => by rw [← renameEnv_push]; exact evalExprPRec_equivariant p ops s t recFn recFn' hrec (push env v) f)
  | .foldBag op bag base => checkVal_bin_equiv p (Val.foldBag ops.toAtomOps op) (Val.foldBag_rename p ops.toAtomOps op)
      (evalExprPRec_equivariant p ops s t recFn recFn' hrec env bag) (evalExprPRec_equivariant p ops s t recFn recFn' hrec env base)
  | .ite cond yes no => by
    simp only [evalExprPRec, evalFormPRec_equivariant p ops s t recFn recFn' hrec env cond]
    cases evalFormPRec ops s t recFn env cond with
    | none => rfl
    | some b =>
      cases b with
      | true => exact evalExprPRec_equivariant p ops s t recFn recFn' hrec env yes
      | false => exact evalExprPRec_equivariant p ops s t recFn recFn' hrec env no
  | .letBind val body => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env val]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun vv => ?_)
    rw [← renameEnv_push]
    exact evalExprPRec_equivariant p ops s t recFn recFn' hrec (push env vv) body
  | .ofForm f => by
    simp only [evalExprPRec, evalFormPRec_equivariant p ops s t recFn recFn' hrec env f]
    cases evalFormPRec ops s t recFn env f <;> rfl
  | .atomOp id args => by
    simp only [evalExprPRec, evalExprListPRec_equivariant p ops s t recFn recFn' hrec env args]
    refine optBind_map_val (List.map (renameVal p)) (renameVal p) _ _ _ (fun vs => ?_)
    rw [collectAtoms_rename]
    cases collectAtoms vs with
    | none => rfl
    | some as =>
      simp only [Option.bind_some]
      cases ops.atomOpP id as <;> rfl
  | .atomSetOp id args => by
    simp only [evalExprPRec, evalExprListPRec_equivariant p ops s t recFn recFn' hrec env args]
    refine optBind_map_val (List.map (renameVal p)) (renameVal p) _ _ _ (fun vs => ?_)
    rw [collectAtoms_rename]
    cases collectAtoms vs with
    | none => rfl
    | some as =>
      simp only [Option.bind_some]
      cases ops.atomSetOpP id as with
      | none => rfl
      | some rs =>
        simp only [Option.map_some]
        rw [Val.rename_set, List.map_map]
        rfl
  | .atomSetAgg id x => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env x]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun sv => ?_)
    rw [propext (Val.allAtoms_rename p sv)]
    split
    · have hpred : (fun a => Val.mem (Val.atom a) (renameVal p sv)) = (fun a => Val.mem (Val.atom a) sv) := by
        funext a; exact propext (Val.mem_rename p (Val.atom a) sv)
      rw [hpred]
      cases ops.atomSetAggP id (fun a => Val.mem (Val.atom a) sv) <;> rfl
    · rfl
  | .atomChoose dom pred => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env dom]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun sv => ?_)
    rw [propext (Val.allAtoms_rename p sv)]
    split
    · have hdom : (fun a => Val.mem (Val.atom a) (renameVal p sv)) = (fun a => Val.mem (Val.atom a) sv) := by
        funext a; exact propext (Val.mem_rename p (Val.atom a) sv)
      have hpred : (fun a => evalFormPRec ops (renameState p s) (renameState p t) recFn' (push (renameEnv p env) (Val.atom a)) pred) =
          (fun a => evalFormPRec ops s t recFn (push env (Val.atom a)) pred) := by
        funext a
        have hf := evalFormPRec_equivariant p ops s t recFn recFn' hrec (push env (Val.atom a)) pred
        rwa [renameEnv_push] at hf
      rw [hdom, hpred]
      cases ops.chooseAtomP (fun a => Val.mem (Val.atom a) sv) (fun a => evalFormPRec ops s t recFn (push env (Val.atom a)) pred) <;> rfl
    · rfl
  | .chooseKeyFree dom pred => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env dom]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun sv => ?_)
    rw [propext (Val.allKeyFree_rename p sv)]
    split
    · have hdom : (fun r => Val.mem (liftKeyFree r) (renameVal p sv)) = (fun r => Val.mem (liftKeyFree r) sv) := by
        funext r
        have hm := Val.mem_rename p (liftKeyFree r) sv
        rw [liftKeyFree_rename] at hm
        exact propext hm
      have hpred : (fun r => evalFormPRec ops (renameState p s) (renameState p t) recFn' (push (renameEnv p env) (liftKeyFree r)) pred) =
          (fun r => evalFormPRec ops s t recFn (push env (liftKeyFree r)) pred) := by
        funext r
        have hf := evalFormPRec_equivariant p ops s t recFn recFn' hrec (push env (liftKeyFree r)) pred
        rwa [renameEnv_push, liftKeyFree_rename] at hf
      rw [hdom, hpred]
      cases ops.chooseKeyFreeP (fun r => Val.mem (liftKeyFree r) sv)
          (fun r => evalFormPRec ops s t recFn (push env (liftKeyFree r)) pred) with
      | none => rfl
      | some r => simp only [Option.map_some, liftKeyFree_rename]
    · rfl
  | .fixSet bound init step => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env init]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun iv => ?_)
    exact evalFixSetP_rename p _ _ (fun v => by
      rw [← renameEnv_push]; exact evalExprPRec_equivariant p ops s t recFn recFn' hrec (push env v) step) bound iv
  | .iterRec _ init cond step base => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env init]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun iv => ?_)
    exact evalIterRecP_rename p _ _ (fun v => by
        rw [← renameEnv_push]; exact evalFormPRec_equivariant p ops s t recFn recFn' hrec (push env v) cond)
      _ _ (fun v => by
        rw [← renameEnv_push]; exact evalExprPRec_equivariant p ops s t recFn recFn' hrec (push env v) step)
      _ _ (fun v => by
        rw [← renameEnv_push]; exact evalExprPRec_equivariant p ops s t recFn recFn' hrec (push env v) base) iv
  | .letRec _ init body => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env init]
    refine optBind_map_val (renameVal p) (renameVal p) _ _ _ (fun iv => ?_)
    exact evalRecLoopP_rename p _ _ (fun f f' hf v => by
      rw [← renameEnv_push]; exact evalExprPRec_equivariant p ops s t f f' hf (push env v) body) iv
  | .recCall arg => by
    simp only [evalExprPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env arg]
    exact optBind_map_val (renameVal p) (renameVal p) _ recFn recFn' hrec

theorem evalExprListPRec_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A)
    (recFn recFn' : Val sizes A → Option (Val sizes A))
    (hrec : ∀ v, recFn' (renameVal p v) = (recFn v).map (renameVal p))
    (env : Env sizes A) :
    ∀ es : List (Expr d V),
      evalExprListPRec ops (renameState p s) (renameState p t) recFn' (renameEnv p env) es =
        (evalExprListPRec ops s t recFn env es).map (List.map (renameVal p))
  | [] => rfl
  | e :: es => by
    simp only [evalExprListPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env e,
      evalExprListPRec_equivariant p ops s t recFn recFn' hrec env es]
    refine optBind_map_val (renameVal p) (List.map (renameVal p)) _ _ _ (fun v => ?_)
    exact optMap_map_val (List.map (renameVal p)) (List.map (renameVal p)) _ _ _ (fun _ => rfl)

theorem evalRecPairsPRec_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A)
    (recFn recFn' : Val sizes A → Option (Val sizes A))
    (hrec : ∀ v, recFn' (renameVal p v) = (recFn v).map (renameVal p))
    (env : Env sizes A) :
    ∀ fs : List (Nat × Expr d V),
      evalRecPairsPRec ops (renameState p s) (renameState p t) recFn' (renameEnv p env) fs =
        (evalRecPairsPRec ops s t recFn env fs).map (List.map (fun kv => (renameVal p kv.1, renameVal p kv.2)))
  | [] => rfl
  | (_, e) :: rest => by
    simp only [evalRecPairsPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env e,
      evalRecPairsPRec_equivariant p ops s t recFn recFn' hrec env rest]
    refine optBind_map_val (renameVal p) _ _ _ _ (fun v => ?_)
    exact optMap_map_val _ _ _ _ _ (fun _ => rfl)

theorem evalRecSetPairsPRec_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A)
    (recFn recFn' : Val sizes A → Option (Val sizes A))
    (hrec : ∀ v, recFn' (renameVal p v) = (recFn v).map (renameVal p))
    (env : Env sizes A) :
    ∀ fs : List (Nat × Expr d V),
      evalRecSetPairsPRec ops (renameState p s) (renameState p t) recFn' (renameEnv p env) fs =
        (evalRecSetPairsPRec ops s t recFn env fs).map (List.map (fun kv => (kv.1, renameVal p kv.2)))
  | [] => rfl
  | (_, e) :: rest => by
    simp only [evalRecSetPairsPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env e,
      evalRecSetPairsPRec_equivariant p ops s t recFn recFn' hrec env rest]
    refine optBind_map_val (renameVal p) _ _ _ _ (fun v => ?_)
    exact optMap_map_val _ _ _ _ _ (fun _ => rfl)

theorem evalFormPRec_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A)
    (recFn recFn' : Val sizes A → Option (Val sizes A))
    (hrec : ∀ v, recFn' (renameVal p v) = (recFn v).map (renameVal p))
    (env : Env sizes A) :
    ∀ f : Form d V,
      evalFormPRec ops (renameState p s) (renameState p t) recFn' (renameEnv p env) f =
        evalFormPRec ops s t recFn env f
  | .truth _ => rfl
  | .ofExpr e => by
    simp only [evalFormPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env e]
    refine optBind_map_eq (renameVal p) _ _ _ (fun ev => ?_)
    rw [Val.asAtom_rename]
  | .eq a b => by
    simp only [evalFormPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env a,
      evalExprPRec_equivariant p ops s t recFn recFn' hrec env b]
    refine optBind_map_eq (renameVal p) _ _ _ (fun av => ?_)
    refine optMap_map_eq (renameVal p) _ _ _ (fun bv => ?_)
    exact congrArg (fun q => @decide q (Classical.propDecidable _)) (propext (renameVal_injective p))
  | .mem elem set => by
    simp only [evalFormPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env elem,
      evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env set]
    refine optBind_map_eq (renameVal p) _ _ _ (fun ev => ?_)
    refine optMap_map_eq (renamePred p) _ _ _ (fun P => ?_)
    exact congrArg (fun q => @decide q (Classical.propDecidable _)) (congrArg P (renameVal_inverse p ev))
  | .subsetEq sub sup => by
    simp only [evalFormPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env sub,
      evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env sup]
    refine optBind_map_eq (renameVal p) _ _ _ (fun sv => ?_)
    refine optBind_map_eq (renamePred p) _ _ _ (fun P => ?_)
    rw [propext (Val.isSet_rename p sv)]
    split
    · have hsub : (∀ v, Val.mem v (renameVal p sv) → P (renameVal p.inverse v)) ↔ (∀ v, Val.mem v sv → P v) := by
        constructor
        · intro h v hv
          have := h (renameVal p v) ((Val.mem_rename p v sv).mpr hv)
          rwa [renameVal_inverse] at this
        · intro h v hv
          have hv' : Val.mem (renameVal p.inverse v) sv := by
            have := (Val.mem_rename p (renameVal p.inverse v) sv).mp
            rw [renameVal_right] at this
            exact this hv
          exact h _ hv'
      exact congrArg (fun q => some (@decide q (Classical.propDecidable _))) (propext hsub)
    · rfl
  | .isFiniteSet e => by
    simp only [evalFormPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env e]
    refine optMap_map_eq (renameVal p) _ _ _ (fun ev => ?_)
    exact congrArg (fun q => @decide q (Classical.propDecidable _)) (propext (Val.isFinite_rename p ev))
  | .isABag b => by
    simp only [evalFormPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env b]
    refine optMap_map_eq (renameVal p) _ _ _ (fun bv => ?_)
    exact congrArg (fun q => @decide q (Classical.propDecidable _)) (propext (Val.isABag_rename p ops.toAtomOps bv))
  | .bagIn elem bag => by
    simp only [evalFormPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env elem,
      evalExprPRec_equivariant p ops s t recFn recFn' hrec env bag]
    refine optBind_map_eq (renameVal p) _ _ _ (fun ev => ?_)
    refine optMap_map_eq (renameVal p) _ _ _ (fun bv => ?_)
    exact congrArg (fun q => @decide q (Classical.propDecidable _)) (propext (Val.bagIn_rename p ops.toAtomOps ev bv))
  | .sqSubseteq b1 b2 => by
    simp only [evalFormPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env b1,
      evalExprPRec_equivariant p ops s t recFn recFn' hrec env b2]
    refine optBind_map_eq (renameVal p) _ _ _ (fun v1 => ?_)
    refine optMap_map_eq (renameVal p) _ _ _ (fun v2 => ?_)
    exact congrArg (fun q => @decide q (Classical.propDecidable _)) (propext (Val.sqSubseteq_rename p ops.toAtomOps v1 v2))
  | .conj a b => by
    simp only [evalFormPRec, evalFormPRec_equivariant p ops s t recFn recFn' hrec env a]
    cases evalFormPRec ops s t recFn env a with
    | none => rfl
    | some ba =>
      cases ba with
      | false => rfl
      | true => exact evalFormPRec_equivariant p ops s t recFn recFn' hrec env b
  | .disj a b => by
    simp only [evalFormPRec, evalFormPRec_equivariant p ops s t recFn recFn' hrec env a]
    cases evalFormPRec ops s t recFn env a with
    | none => rfl
    | some ba =>
      cases ba with
      | true => rfl
      | false => exact evalFormPRec_equivariant p ops s t recFn recFn' hrec env b
  | .neg a => congrArg (Option.map (!·)) (evalFormPRec_equivariant p ops s t recFn recFn' hrec env a)
  | .impl a b => by
    simp only [evalFormPRec, evalFormPRec_equivariant p ops s t recFn recFn' hrec env a]
    cases evalFormPRec ops s t recFn env a with
    | none => rfl
    | some ba =>
      cases ba with
      | false => rfl
      | true => exact evalFormPRec_equivariant p ops s t recFn recFn' hrec env b
  | .iff a b => by
    simp only [evalFormPRec, evalFormPRec_equivariant p ops s t recFn recFn' hrec env a,
      evalFormPRec_equivariant p ops s t recFn recFn' hrec env b]
  | .ite cond yes no => by
    simp only [evalFormPRec, evalFormPRec_equivariant p ops s t recFn recFn' hrec env cond]
    cases evalFormPRec ops s t recFn env cond with
    | none => rfl
    | some bc =>
      cases bc with
      | true => exact evalFormPRec_equivariant p ops s t recFn recFn' hrec env yes
      | false => exact evalFormPRec_equivariant p ops s t recFn recFn' hrec env no
  | .letBind val body => by
    simp only [evalFormPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env val]
    refine optBind_map_eq (renameVal p) _ _ _ (fun vv => ?_)
    rw [← renameEnv_push]
    exact evalFormPRec_equivariant p ops s t recFn recFn' hrec (push env vv) body
  | .all dom body =>
    quantP_equiv p ops.scanAllKeyFree (fun D f => ∀ v, D v → f v = some true)
      (fun D f f' hf => ⟨fun h v hv => by have h1 := h (renameVal p v) (by dsimp only [renamePred]; rwa [renameVal_inverse]); rwa [hf v] at h1,
        fun h v hv => by have hb := hf (renameVal p.inverse v); rw [renameVal_right] at hb; exact hb.trans (h _ hv)⟩)
      (evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env dom)
      (fun v => evalFormPRec ops s t recFn (push env v) body)
      (fun v => evalFormPRec ops (renameState p s) (renameState p t) recFn' (push (renameEnv p env) v) body)
      (fun v => by rw [← renameEnv_push]; exact evalFormPRec_equivariant p ops s t recFn recFn' hrec (push env v) body)
  | .some dom body =>
    quantP_equiv p ops.scanSomeKeyFree (fun D f => ∃ v, D v ∧ f v = some true)
      (fun D f f' hf => ⟨fun ⟨v, hv, ht⟩ => ⟨renameVal p.inverse v, hv, by have hb := hf (renameVal p.inverse v); rw [renameVal_right] at hb; exact hb.symm.trans ht⟩,
        fun ⟨v, hv, ht⟩ => ⟨renameVal p v, by dsimp only [renamePred]; rwa [renameVal_inverse], (hf v).trans ht⟩⟩)
      (evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env dom)
      (fun v => evalFormPRec ops s t recFn (push env v) body)
      (fun v => evalFormPRec ops (renameState p s) (renameState p t) recFn' (push (renameEnv p env) v) body)
      (fun v => by rw [← renameEnv_push]; exact evalFormPRec_equivariant p ops s t recFn recFn' hrec (push env v) body)
  | .atomRel id args => by
    simp only [evalFormPRec, evalExprListPRec_equivariant p ops s t recFn recFn' hrec env args]
    refine optBind_map_eq (List.map (renameVal p)) _ _ _ (fun vs => ?_)
    rw [collectAtoms_rename]

theorem evalSetPredPRec_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A)
    (recFn recFn' : Val sizes A → Option (Val sizes A))
    (hrec : ∀ v, recFn' (renameVal p v) = (recFn v).map (renameVal p))
    (env : Env sizes A) :
    ∀ sp : SetPred d V,
      evalSetPredPRec ops (renameState p s) (renameState p t) recFn' (renameEnv p env) sp =
        (evalSetPredPRec ops s t recFn env sp).map (renamePred p)
  | .expr e => by
    simp only [evalSetPredPRec, evalExprPRec_equivariant p ops s t recFn recFn' hrec env e]
    refine optBind_map_val (renameVal p) (renamePred p) _ _ _ (fun sv => ?_)
    rw [propext (Val.isSet_rename p sv)]
    split
    · apply congrArg some
      funext v
      have hm := Val.mem_rename p (renameVal p.inverse v) sv
      rw [renameVal_right] at hm
      exact propext hm
    · rfl
  | .atomPred id => by
    simp only [evalSetPredPRec, Option.map_some]
    apply congrArg some
    funext v
    dsimp only [renamePred]
    rw [Val.asAtom_rename]
  | .group mask => by
    simp only [evalSetPredPRec, Option.map_some]
    apply congrArg some
    funext v
    dsimp only [renamePred]
    have hm := Val.mem_rename p (renameVal p.inverse v) (Val.groupSet mask)
    rw [renameVal_right, Val.groupSet_rename] at hm
    exact propext hm
  | .enum elems => by
    simp only [evalSetPredPRec, evalExprListPRec_equivariant p ops s t recFn recFn' hrec env elems]
    refine optMap_map_val (List.map (renameVal p)) (renamePred p) _ _ _ (fun xs => ?_)
    funext v
    dsimp only [renamePred]
    apply propext
    constructor
    · intro hv
      rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
      rwa [renameVal_inverse]
    · intro hv
      have : renameVal p (renameVal p.inverse v) ∈ xs.map (renameVal p) := List.mem_map_of_mem hv
      rwa [renameVal_right] at this
  | .cup a b => by
    simp only [evalSetPredPRec, evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env a,
      evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env b]
    refine optBind_map_val (renamePred p) (renamePred p) _ _ _ (fun Pa => ?_)
    exact optMap_map_val (renamePred p) (renamePred p) _ _ _ (fun _ => rfl)
  | .cap a b => by
    simp only [evalSetPredPRec, evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env a,
      evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env b]
    refine optBind_map_val (renamePred p) (renamePred p) _ _ _ (fun Pa => ?_)
    exact optMap_map_val (renamePred p) (renamePred p) _ _ _ (fun _ => rfl)
  | .diff a b => by
    simp only [evalSetPredPRec, evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env a,
      evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env b]
    refine optBind_map_val (renamePred p) (renamePred p) _ _ _ (fun Pa => ?_)
    exact optMap_map_val (renamePred p) (renamePred p) _ _ _ (fun _ => rfl)
  | .subset sp => by
    simp only [evalSetPredPRec, evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env sp]
    refine optMap_map_val (renamePred p) (renamePred p) _ _ _ (fun P => ?_)
    funext v
    dsimp only [renamePred]
    apply propext
    have his : Val.isSet v ↔ Val.isSet (renameVal p.inverse v) := (Val.isSet_rename p.inverse v).symm
    refine and_congr his ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · have hm : Val.mem (renameVal p x) v := by
        have := (Val.mem_rename p.inverse (renameVal p x) v).mp
        rw [renameVal_inverse] at this
        exact this hx
      have := h (renameVal p x) hm
      rwa [renameVal_inverse] at this
    · exact h (renameVal p.inverse x) ((Val.mem_rename p.inverse x v).mpr hx)
  | .seq sp => by
    simp only [evalSetPredPRec, evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env sp]
    refine optMap_map_val (renamePred p) (renamePred p) _ _ _ (fun P => ?_)
    funext v
    dsimp only [renamePred]
    rw [Val.seqElems_rename]
    cases Val.seqElems v with
    | none => rfl
    | some xs =>
      simp only [Option.map_some]
      apply propext
      constructor
      · intro h x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact h y hy
      · intro h x hx
        exact h (renameVal p.inverse x) (List.mem_map_of_mem hx)
  | .times ps => by
    simp only [evalSetPredPRec, evalSetPredListPRec_equivariant p ops s t recFn recFn' hrec env ps]
    refine optMap_map_val _ (renamePred p) _ _ _ (fun Ps => ?_)
    funext v
    dsimp only [renamePred]
    rw [Val.seqElems_rename]
    cases Val.seqElems v with
    | none => rfl
    | some xs =>
      simp only [Option.map_some]
      exact propext (forall2_rename p Ps xs)
  | .fnSet dom ran => by
    simp only [evalSetPredPRec, evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env dom,
      evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env ran]
    refine optBind_map_val (renamePred p) (renamePred p) _ _ _ (fun Pd => ?_)
    refine optMap_map_val (renamePred p) (renamePred p) _ _ _ (fun Pr => ?_)
    funext v; dsimp only [renamePred]; apply propext
    refine and_congr (Val.isSingleValuedFn_rename p.inverse v).symm (and_congr ?_ ?_)
    · constructor
      · intro h k; have hk := h (renameVal p k); rw [renameVal_inverse] at hk; rw [← hk]
        exact ⟨fun ⟨w, hw⟩ => ⟨renameVal p w, (mapsTo_inv_iff p v k w).mp hw⟩,
          fun ⟨w, hw⟩ => ⟨renameVal p.inverse w, (mapsTo_inv_iff p v k _).mpr (by rwa [renameVal_right])⟩⟩
      · intro h k; rw [← h (renameVal p.inverse k)]
        exact ⟨fun ⟨w, hw⟩ => ⟨renameVal p.inverse w, (Val.mapsTo_rename p.inverse v k w).mpr hw⟩,
          fun ⟨w, hw⟩ => ⟨renameVal p w, by have := (mapsTo_inv_iff p v _ w).mp hw; rwa [renameVal_right] at this⟩⟩
    · exact ⟨fun h k w hw => by have := h (renameVal p k) (renameVal p w) ((mapsTo_inv_iff p v k w).mp hw); rwa [renameVal_inverse] at this,
        fun h k w hw => h (renameVal p.inverse k) (renameVal p.inverse w) ((Val.mapsTo_rename p.inverse v k w).mpr hw)⟩
  | .recSet fields => by
    simp only [evalSetPredPRec, evalRecSetPredsPRec_equivariant p ops s t recFn recFn' hrec env fields]
    refine optMap_map_val _ (renamePred p) _ _ _ (fun Fs => ?_)
    funext v; dsimp only [renamePred]; apply propext
    refine and_congr (Val.isSingleValuedFn_rename p.inverse v).symm (and_congr ?_ ?_)
    · constructor
      · intro h k w hw
        rcases h _ _ ((mapsTo_inv_iff p v k w).mp hw) with ⟨f, hf, hkeq⟩
        rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
        exact ⟨g, hg, by have := congrArg (renameVal p.inverse) hkeq; rwa [renameVal_inverse] at this⟩
      · intro h k w hw
        rcases h _ _ ((Val.mapsTo_rename p.inverse v k w).mpr hw) with ⟨g, hg, hkeq⟩
        exact ⟨(g.1, fun u => g.2 (renameVal p.inverse u)), List.mem_map_of_mem hg, by have := congrArg (renameVal p) hkeq; rwa [renameVal_right] at this⟩
    · constructor
      · intro h f hf
        rcases h (f.1, fun u => f.2 (renameVal p.inverse u)) (List.mem_map_of_mem hf) with ⟨⟨w, hw⟩, hall⟩
        refine ⟨⟨renameVal p.inverse w, (Val.mapsTo_rename p.inverse v (Val.atom (ops.atomVal f.1)) w).mpr hw⟩, fun w' hw' => ?_⟩
        have hres := hall (renameVal p w') ((mapsTo_inv_iff p v (Val.atom (ops.atomVal f.1)) w').mp hw')
        dsimp only at hres; rwa [renameVal_inverse] at hres
      · intro h f hf
        rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
        rcases h g hg with ⟨⟨w, hw⟩, hall⟩
        exact ⟨⟨renameVal p w, (mapsTo_inv_iff p v (Val.atom (ops.atomVal g.1)) w).mp hw⟩,
          fun w' hw' => hall (renameVal p.inverse w') ((Val.mapsTo_rename p.inverse v (Val.atom (ops.atomVal g.1)) w').mpr hw')⟩
  | .filter dom pred => by
    simp only [evalSetPredPRec, evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env dom]
    refine optBind_map_val (renamePred p) (renamePred p) _ _ _ (fun D => ?_)
    have hpred : ∀ v, evalFormPRec ops (renameState p s) (renameState p t) recFn' (push (renameEnv p env) (renameVal p v)) pred =
        evalFormPRec ops s t recFn (push env v) pred := by
      intro v; rw [← renameEnv_push]; exact evalFormPRec_equivariant p ops s t recFn recFn' hrec (push env v) pred
    have hnone : (∃ v, D (renameVal p.inverse v) ∧
          (evalFormPRec ops (renameState p s) (renameState p t) recFn' (push (renameEnv p env) v) pred).isNone = true) ↔
        (∃ v, D v ∧ (evalFormPRec ops s t recFn (push env v) pred).isNone = true) := by
      constructor
      · rintro ⟨v, hv, hn⟩
        refine ⟨renameVal p.inverse v, hv, ?_⟩
        have hb := hpred (renameVal p.inverse v)
        rw [renameVal_right] at hb
        rwa [← hb]
      · rintro ⟨v, hv, hn⟩
        exact ⟨renameVal p v, by rwa [renameVal_inverse], by rwa [hpred v]⟩
    rw [propext hnone]
    split
    · rfl
    · apply congrArg some
      funext v
      have hb := hpred (renameVal p.inverse v)
      rw [renameVal_right] at hb
      rw [hb]

theorem evalSetPredListPRec_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A)
    (recFn recFn' : Val sizes A → Option (Val sizes A))
    (hrec : ∀ v, recFn' (renameVal p v) = (recFn v).map (renameVal p))
    (env : Env sizes A) :
    ∀ ps : List (SetPred d V),
      evalSetPredListPRec ops (renameState p s) (renameState p t) recFn' (renameEnv p env) ps =
        (evalSetPredListPRec ops s t recFn env ps).map (List.map (renamePred p))
  | [] => rfl
  | sp :: ps => by
    simp only [evalSetPredListPRec, evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env sp,
      evalSetPredListPRec_equivariant p ops s t recFn recFn' hrec env ps]
    refine optBind_map_val (renamePred p) _ _ _ _ (fun P => ?_)
    exact optMap_map_val _ _ _ _ _ (fun _ => rfl)

theorem evalRecSetPredsPRec_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A)
    (recFn recFn' : Val sizes A → Option (Val sizes A))
    (hrec : ∀ v, recFn' (renameVal p v) = (recFn v).map (renameVal p))
    (env : Env sizes A) :
    ∀ fs : List (Nat × SetPred d V),
      evalRecSetPredsPRec ops (renameState p s) (renameState p t) recFn' (renameEnv p env) fs =
        (evalRecSetPredsPRec ops s t recFn env fs).map (List.map (fun fp => (fp.1, fun v => fp.2 (renameVal p.inverse v))))
  | [] => rfl
  | (_, sp) :: rest => by
    simp only [evalRecSetPredsPRec, evalSetPredPRec_equivariant p ops s t recFn recFn' hrec env sp,
      evalRecSetPredsPRec_equivariant p ops s t recFn recFn' hrec env rest]
    refine optBind_map_val (renamePred p) _ _ _ _ (fun P => ?_)
    exact optMap_map_val _ _ _ _ _ (fun _ => rfl)
end

theorem evalExprP_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A) (env : Env sizes A) (e : Expr d V) :
    evalExprP ops (renameState p s) (renameState p t) (renameEnv p env) e =
      (evalExprP ops s t env e).map (renameVal p) :=
  evalExprPRec_equivariant p ops s t (fun _ => none) (fun _ => none) (fun _ => rfl) env e

theorem evalFormP_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A) (env : Env sizes A) (f : Form d V) :
    evalFormP ops (renameState p s) (renameState p t) (renameEnv p env) f =
      evalFormP ops s t env f :=
  evalFormPRec_equivariant p ops s t (fun _ => none) (fun _ => none) (fun _ => rfl) env f

theorem evalSetPredP_equivariant {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A] (p : GroupPerm sizes)
    (ops : PartialAtomOps A) (s t : State V sizes A) (env : Env sizes A) (sp : SetPred d V) :
    evalSetPredP ops (renameState p s) (renameState p t) (renameEnv p env) sp =
      (evalSetPredP ops s t env sp).map (renamePred p) :=
  evalSetPredPRec_equivariant p ops s t (fun _ => none) (fun _ => none) (fun _ => rfl) env sp


end
end TlxOptimization.EquivRule
