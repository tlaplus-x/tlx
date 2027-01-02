/- Certified composition of unobserved-variable and inductive nested
fixed-schema record-leaf erasure (`ErasureCertificate.lean`) with generic
recursive equivariant symmetry (`EquivSymCertificate.lean`) over one shared
concrete source model.

Every partially-erased nested record variable `partialVar r` is connected to
its inductive `RecordSchema` and to `EquivRule`'s lowered `initBranches` /
`stepBranches` via kernel-decided syntactic conformance (`formEnforcesSchema`),
ensuring projection/reconstruction (`project_reconstruct`,
`reconstruct_project_valid`, `extract_reconstruct`), live-sibling preservation
(`live_sibling_reads_original`), `DOMAIN` stability (`domain_preserved`),
inductive schema conformance (`schema_invariant`), and shadowed-term
definedness (`shadowed_init_defined`, `shadowed_step_defined`) hold across
the exact composed certificate. -/
set_option autoImplicit false
namespace TlxOptimization.ErasedEquivRule
open TlxOptimization EquivRule ErasureRule
noncomputable section

structure Branch (d : Nat) (V : Type) where
  guardId : Nat
  bounds : List (SetPred d V)
  body : Form d V

def evalBranchWithWitness {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) :
    List (SetPred d V) → List (Val sizes A) → Form d V → Prop
  | [], [], body => evalForm ops s t env body
  | dom :: doms, w :: ws, body =>
      evalSetPred ops s t env dom w ∧ evalBranchWithWitness ops s t (push env w) doms ws body
  | _, _, _ => False

def branchToForm {d : Nat} {V : Type} : List (SetPred d V) → Form d V → Form d V
  | [], body => body
  | dom :: doms, body => .some dom (branchToForm doms body)

def branchesToForm {d : Nat} {V : Type} : List (Branch d V) → Form d V
  | [] => .truth false
  | b :: bs => .disj (branchToForm b.bounds b.body) (branchesToForm bs)

private theorem exists_witness_iff_branchToForm {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) :
    ∀ (doms : List (SetPred d V)) (env : Env sizes A) (body : Form d V),
      (∃ ws : List (Val sizes A), evalBranchWithWitness ops s t env doms ws body) ↔
        evalForm ops s t env (branchToForm doms body)
  | [], env, body => by
    constructor
    · rintro ⟨ws, h⟩
      cases ws with
      | nil => exact h
      | cons _ _ => exact False.elim h
    · intro h
      exact ⟨[], h⟩
  | dom :: doms, env, body => by
    simp only [branchToForm, evalForm]
    constructor
    · rintro ⟨ws, h⟩
      cases ws with
      | nil => exact False.elim h
      | cons w ws' =>
        exact ⟨w, h.1, (exists_witness_iff_branchToForm ops s t doms (push env w) body).mp ⟨ws', h.2⟩⟩
    · rintro ⟨w, hw, hrest⟩
      obtain ⟨ws', hws'⟩ := (exists_witness_iff_branchToForm ops s t doms (push env w) body).mpr hrest
      exact ⟨w :: ws', hw, hws'⟩

private theorem exists_branch_iff_branchesToForm {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) (env : Env sizes A) :
    ∀ (bs : List (Branch d V)),
      (∃ (b : Fin bs.length) (ws : List (Val sizes A)),
        evalBranchWithWitness ops s t env (bs[b.val]'b.isLt).bounds ws (bs[b.val]'b.isLt).body) ↔
        evalForm ops s t env (branchesToForm bs)
  | [] => by
    constructor
    · rintro ⟨b, _⟩
      exact Fin.elim0 b
    · intro h
      simp only [branchesToForm, evalForm] at h
      exact Bool.noConfusion h
  | b0 :: bs => by
    simp only [branchesToForm, evalForm]
    constructor
    · rintro ⟨b, ws, h⟩
      cases b using Fin.cases with
      | zero =>
        left
        exact (exists_witness_iff_branchToForm ops s t b0.bounds env b0.body).mp ⟨ws, h⟩
      | succ b' =>
        right
        exact (exists_branch_iff_branchesToForm ops s t env bs).mp ⟨b', ws, h⟩
    · rintro (h | h)
      · obtain ⟨ws, hws⟩ := (exists_witness_iff_branchToForm ops s t b0.bounds env b0.body).mpr h
        exact ⟨⟨0, Nat.zero_lt_succ _⟩, ws, hws⟩
      · obtain ⟨b', ws, hws⟩ := (exists_branch_iff_branchesToForm ops s t env bs).mpr h
        exact ⟨b'.succ, ws, hws⟩

private theorem evalBranchWithWitness_body {d : Nat} {sizes : Fin d → Nat} {V A : Type} [HasNatAtom A]
    (ops : AtomOps A) (s t : State V sizes A) :
    ∀ (doms : List (SetPred d V)) (ws : List (Val sizes A)) (env : Env sizes A) (body : Form d V),
      evalBranchWithWitness ops s t env doms ws body →
      ∃ env', evalForm ops s t env' body
  | [], [], env, _, h => ⟨env, h⟩
  | _ :: doms, w :: ws, env, body, h =>
      evalBranchWithWitness_body ops s t doms ws (push env w) body h.2
  | [], _ :: _, _, _, h => False.elim h
  | _ :: _, [], _, _, h => False.elim h

abbrev LeafVal {d : Nat} (sizes : Fin d → Nat) (A H : Type) [HasNatAtom A] := Sum (Val sizes A) H

/- Schema conformance refined with live/dead leaf tag separation: live leaves
   hold `Sum.inl v : L` and dead leaves hold `Sum.inr h : H`. -/
mutual
  def rvalLiveTyped {L H : Type} : RecordSchema → RVal (Sum L H) → Prop
    | .leaf true, .leaf (.inl _) => True
    | .leaf false, .leaf (.inr _) => True
    | .record sfs, .record vfs => rvalLiveTypedFields sfs vfs
    | _, _ => False

  def rvalLiveTypedFields {L H : Type} :
      List (String × RecordSchema) → List (String × RVal (Sum L H)) → Prop
    | [], [] => True
    | (sk, sc) :: srest, (vk, vc) :: vrest =>
        sk = vk ∧ rvalLiveTyped sc vc ∧ rvalLiveTypedFields srest vrest
    | _, _ => False
end

mutual
  theorem rvalLiveTyped_conforms {L H : Type} :
      ∀ {s : RecordSchema} {v : RVal (Sum L H)},
        rvalLiveTyped s v → conforms s v
    | .leaf true, .leaf (.inl _), _ => trivial
    | .leaf false, .leaf (.inr _), _ => trivial
    | .record _, .record _, h => rvalLiveTypedFields_conforms h

  theorem rvalLiveTypedFields_conforms {L H : Type} :
      ∀ {sfs : List (String × RecordSchema)} {vfs : List (String × RVal (Sum L H))},
        rvalLiveTypedFields sfs vfs → conformsFields sfs vfs
    | [], [], _ => trivial
    | (_, _) :: _, (_, _) :: _, ⟨hk, hc, hr⟩ =>
        ⟨hk, rvalLiveTyped_conforms hc, rvalLiveTypedFields_conforms hr⟩
end

mutual
  theorem projectVal_liveTyped {L H : Type} :
      ∀ {s : RecordSchema} {v : RVal (Sum L H)},
        rvalLiveTyped s v → rvalLiveTyped s.projected (projectVal s v)
    | .leaf true, .leaf (.inl _), _ => trivial
    | .leaf false, .leaf (.inr _), _ => trivial
    | .record _, .record _, h => projectFields_liveTyped h

  theorem projectFields_liveTyped {L H : Type} :
      ∀ {sfs : List (String × RecordSchema)} {vfs : List (String × RVal (Sum L H))},
        rvalLiveTypedFields sfs vfs → rvalLiveTypedFields (projectedFields sfs) (projectFields sfs vfs)
    | [], [], _ => trivial
    | (_, sc) :: srest, (_, vc) :: vrest, ⟨hk, hc, hr⟩ => by
        simp only [projectedFields, projectFields]
        cases hlive : sc.hasLive
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact projectFields_liveTyped hr
        · simp only [↓reduceIte]
          exact ⟨hk, projectVal_liveTyped hc, projectFields_liveTyped hr⟩
end

mutual
  theorem buildDeadVal_liveTyped (L : Type) {H : Type}
      (deadVal : FieldPath → H) (pfx : FieldPath) :
      ∀ {s : RecordSchema}, s.hasLive = false →
        rvalLiveTyped (L := L) s (buildDeadVal (fun p => Sum.inr (deadVal p)) pfx s)
    | .leaf false, _ => trivial
    | .record _, hnl => buildDeadFields_liveTyped L deadVal pfx hnl

  theorem buildDeadFields_liveTyped (L : Type) {H : Type}
      (deadVal : FieldPath → H) (pfx : FieldPath) :
      ∀ {sfs : List (String × RecordSchema)}, hasLiveFields sfs = false →
        rvalLiveTypedFields (L := L) sfs (buildDeadFields (fun p => Sum.inr (deadVal p)) pfx sfs)
    | [], _ => trivial
    | (sk, sc) :: srest, hnl => by
        simp only [hasLiveFields, Bool.or_eq_false_iff] at hnl
        exact ⟨rfl, buildDeadVal_liveTyped L deadVal (pfx ++ [sk]) hnl.1,
          buildDeadFields_liveTyped L deadVal pfx hnl.2⟩
end

mutual
  theorem reconstructVal_liveTyped {L H : Type}
      (deadVal : FieldPath → H) (pfx : FieldPath) :
      ∀ {s : RecordSchema} {pv : RVal (Sum L H)},
        rvalLiveTyped s.projected pv →
        rvalLiveTyped s (reconstructVal (fun p => Sum.inr (deadVal p)) pfx s pv)
    | .leaf true, .leaf (.inl _), _ => trivial
    | .leaf false, _, _ => trivial
    | .record _, .record _, h => reconstructFields_liveTyped deadVal pfx h

  theorem reconstructFields_liveTyped {L H : Type}
      (deadVal : FieldPath → H) (pfx : FieldPath) :
      ∀ {sfs : List (String × RecordSchema)} {pvfs : List (String × RVal (Sum L H))},
        rvalLiveTypedFields (projectedFields sfs) pvfs →
        rvalLiveTypedFields sfs (reconstructFields (fun p => Sum.inr (deadVal p)) pfx sfs pvfs)
    | [], [], _ => trivial
    | (sk, sc) :: srest, pvfs, h => by
        simp only [projectedFields] at h
        cases hlive : sc.hasLive
        · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h
          simp only [reconstructFields, hlive, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, buildDeadVal_liveTyped L deadVal (pfx ++ [sk]) hlive,
            reconstructFields_liveTyped deadVal pfx h⟩
        · simp only [hlive, ↓reduceIte] at h
          cases pvfs with
          | nil => exact False.elim h
          | cons hd tl =>
              rcases hd with ⟨pk, pvc⟩
              rcases h with ⟨hk, hpc, hpr⟩
              simp only [reconstructFields, hlive, ↓reduceIte]
              exact ⟨rfl, reconstructVal_liveTyped deadVal (pfx ++ [sk]) hpc,
                reconstructFields_liveTyped deadVal pfx hpr⟩
end

theorem lookupLeaf_dead_inr_of_liveTyped {L H : Type} :
    ∀ (p : FieldPath) {s : RecordSchema} {v : RVal (Sum L H)},
      rvalLiveTyped s v → s.isDeadLeaf p = true →
      ∃ h : H, v.lookupLeaf p = some (.inr h)
  | [], .leaf false, .leaf (.inr h), _, _ => ⟨h, rfl⟩
  | k :: rest, .record sfs, .record vfs, ht, hd => by
      rw [isDeadLeaf_iff] at hd
      simp only [RecordSchema.lookupPath] at hd
      cases hlu : assocLookup sfs k with
      | none => rw [hlu] at hd; cases hd
      | some sc =>
          rw [hlu] at hd
          obtain ⟨vc, hvlu, hsub⟩ := lookup_liveTypedFields ht hlu
          have hsd : sc.isDeadLeaf rest = true := (isDeadLeaf_iff sc rest).mpr hd
          obtain ⟨h, hh⟩ := lookupLeaf_dead_inr_of_liveTyped rest hsub hsd
          simpa [RVal.lookupLeaf, RVal.lookupPath, hvlu] using (⟨h, hh⟩ : ∃ h, vc.lookupLeaf rest = some (.inr h))
  | _ :: _, .leaf true, .leaf (.inl _), _, hd => by cases hd
  | _ :: _, .leaf false, .leaf (.inr _), _, hd => by cases hd
  | [], .leaf true, .leaf (.inl _), _, hd => by cases hd
  | [], .record _, .record _, _, hd => by cases hd
where
  lookup_liveTypedFields :
      ∀ {sfs : List (String × RecordSchema)} {vfs : List (String × RVal (Sum L H))}
        {k : String} {sc : RecordSchema},
        rvalLiveTypedFields sfs vfs → assocLookup sfs k = some sc →
        ∃ vc, assocLookup vfs k = some vc ∧ rvalLiveTyped sc vc
    | (sk, _) :: _, (_, vc) :: _, k, _, ⟨hk, hsub, hrest⟩, hlu => by
        subst hk
        simp only [assocLookup] at hlu ⊢
        by_cases heq : sk = k
        · simp only [heq, ↓reduceIte] at hlu ⊢
          cases hlu
          exact ⟨vc, rfl, hsub⟩
        · simp only [heq, ↓reduceIte] at hlu ⊢
          exact lookup_liveTypedFields hrest hlu

/- Convert a projected live `RVal` tree into an `EquivRule.Val` nested record
   mapping each field key through `ops.atomVal (keyAtom k)`. -/
mutual
  def projRValToVal {d : Nat} {sizes : Fin d → Nat} {A H : Type} [HasNatAtom A]
      (ops : AtomOps A) (keyAtom : String → Nat) : RVal (LeafVal sizes A H) → Val sizes A
    | .leaf (.inl v) => v
    | .leaf (.inr _) => Val.err
    | .record fs => Val.fn (projRValFieldsToPairs ops keyAtom fs)

  def projRValFieldsToPairs {d : Nat} {sizes : Fin d → Nat} {A H : Type} [HasNatAtom A]
      (ops : AtomOps A) (keyAtom : String → Nat) :
      List (String × RVal (LeafVal sizes A H)) → List (Val sizes A × Val sizes A)
    | [] => []
    | (k, c) :: rest =>
        (Val.atom (ops.atomVal (keyAtom k)), projRValToVal ops keyAtom c) ::
          projRValFieldsToPairs ops keyAtom rest
end

/- Kernel-decidable check that a lowered `EquivRule.Expr` builds a record
   literal tree matching a projected `RecordSchema` under `keyAtom`. -/
mutual
  def exprMatchesSchema {d : Nat} {V : Type} (keyAtom : String → Nat) :
      RecordSchema → Expr d V → Bool
    | .leaf true, _ => true
    | .leaf false, _ => false
    | .record sfs, .recLit efs => exprFieldsMatchSchema keyAtom sfs efs
    | .record _, _ => false

  def exprFieldsMatchSchema {d : Nat} {V : Type} (keyAtom : String → Nat) :
      List (String × RecordSchema) → List (Nat × Expr d V) → Bool
    | [], [] => true
    | (sk, sc) :: srest, (ek, ec) :: erest =>
        decide (ek = keyAtom sk) && exprMatchesSchema keyAtom sc ec &&
          exprFieldsMatchSchema keyAtom srest erest
    | _, _ => false
end

/- Kernel-decidable check that a lowered `EquivRule.Form` enforces that state
   variable `rv` equals a conforming projected record literal (or is unchanged
   on a step branch). -/
def formEnforcesSchema {d : Nat} {V : Type} [DecidableEq V]
    (keyAtom : String → Nat) (primed : Bool) (rv : V) (projSchema : RecordSchema) : Form d V → Bool
  | .conj a b =>
      formEnforcesSchema keyAtom primed rv projSchema a ||
        formEnforcesSchema keyAtom primed rv projSchema b
  | .letBind _ body => formEnforcesSchema keyAtom primed rv projSchema body
  | .eq lhs rhs =>
      if primed then
        match lhs with
        | .primeVar v =>
            decide (v = rv) &&
              match rhs with
              | .var u => decide (u = rv)
              | _ => exprMatchesSchema keyAtom projSchema rhs
        | _ => false
      else
        match lhs with
        | .var v => decide (v = rv) && exprMatchesSchema keyAtom projSchema rhs
        | _ => false
  | _ => false

mutual
  private theorem exprMatchesSchema_sound {d : Nat} {sizes : Fin d → Nat} {V A H : Type} [HasNatAtom A]
      (ops : AtomOps A) (keyAtom : String → Nat)
      (s t : State V sizes A) (recFn : Val sizes A → Val sizes A) (env : Env sizes A) :
      ∀ {sc : RecordSchema} {e : Expr d V},
        exprMatchesSchema keyAtom sc e = true →
        ∃ pv : RVal (LeafVal sizes A H),
          rvalLiveTyped sc pv ∧ evalExprRec ops s t recFn env e = projRValToVal ops keyAtom pv
    | .leaf true, e, _ =>
        ⟨.leaf (.inl (evalExprRec ops s t recFn env e)), trivial, rfl⟩
    | .leaf false, _, hm => by cases hm
    | .record sfs, .recLit efs, hm => by
        obtain ⟨pvfs, ht, heq⟩ := exprFieldsMatchSchema_sound ops keyAtom s t recFn env hm
        exact ⟨.record pvfs, ht, congrArg Val.fn heq⟩
    | .record _, .err, hm | .record _, .atom _, hm | .record _, .var _, hm | .record _, .primeVar _, hm
    | .record _, .localVar _, hm | .record _, .groupSet _, hm | .record _, .seqLit _, hm
    | .record _, .setEnum _, hm | .record _, .colonGt _ _, hm | .record _, .atAt _ _, hm
    | .record _, .fnApp _ _, hm | .record _, .domain _, hm | .record _, .except _ _ _, hm
    | .record _, .fnConstruct _ _, hm | .record _, .setFilter _ _, hm | .record _, .setMap _ _, hm
    | .record _, .cup _ _, hm | .record _, .cap _ _, hm | .record _, .setMinus _ _, hm
    | .record _, .union _, hm | .record _, .powerset _, hm | .record _, .cartesian _, hm
    | .record _, .fnSet _ _, hm | .record _, .recSet _, hm | .record _, .card _, hm
    | .record _, .len _, hm | .record _, .head _, hm | .record _, .tail _, hm
    | .record _, .append _ _, hm | .record _, .concat _ _, hm | .record _, .subseq _ _ _, hm
    | .record _, .selectSeq _ _, hm | .record _, .foldSeq _ _ _ _ _, hm
    | .record _, .foldSetAC _ _ _ _, hm | .record _, .copiesIn _ _, hm | .record _, .bagCup _ _, hm
    | .record _, .bagDiff _ _, hm | .record _, .bagUnion _, hm | .record _, .bagCard _, hm
    | .record _, .bagOfAll _ _, hm | .record _, .foldBag _ _ _, hm | .record _, .ite _ _ _, hm
    | .record _, .letBind _ _, hm | .record _, .ofForm _, hm | .record _, .atomOp _ _, hm
    | .record _, .atomSetOp _ _, hm | .record _, .chooseKeyFree _ _, hm
    | .record _, .fixSet _ _ _, hm | .record _, .iterRec _ _ _ _ _, hm
    | .record _, .letRec _ _ _, hm | .record _, .recCall _, hm => by cases hm

  private theorem exprFieldsMatchSchema_sound {d : Nat} {sizes : Fin d → Nat} {V A H : Type} [HasNatAtom A]
      (ops : AtomOps A) (keyAtom : String → Nat)
      (s t : State V sizes A) (recFn : Val sizes A → Val sizes A) (env : Env sizes A) :
      ∀ {sfs : List (String × RecordSchema)} {efs : List (Nat × Expr d V)},
        exprFieldsMatchSchema keyAtom sfs efs = true →
        ∃ pvfs : List (String × RVal (LeafVal sizes A H)),
          rvalLiveTypedFields sfs pvfs ∧
          evalRecPairsRec ops s t recFn env efs = projRValFieldsToPairs ops keyAtom pvfs
    | [], [], _ => ⟨[], trivial, rfl⟩
    | (sk, sc) :: srest, (ek, ec) :: erest, hm => by
        simp only [exprFieldsMatchSchema, Bool.and_eq_true, decide_eq_true_eq] at hm
        obtain ⟨⟨hek, hsc⟩, hrest⟩ := hm
        subst hek
        obtain ⟨pvc, htc, heqc⟩ := exprMatchesSchema_sound ops keyAtom s t recFn env hsc
        obtain ⟨pvrest, htrest, heqrest⟩ := exprFieldsMatchSchema_sound ops keyAtom s t recFn env hrest
        exact ⟨(sk, pvc) :: pvrest, ⟨rfl, htc, htrest⟩, by
          simp only [evalRecPairsRec, projRValFieldsToPairs, heqc, heqrest]⟩
    | [], _ :: _, hm => by cases hm
    | _ :: _, [], hm => by cases hm
end

private theorem formEnforcesSchema_init_sound {d : Nat} {sizes : Fin d → Nat} {V A H : Type}
    [HasNatAtom A] [DecidableEq V]
    (ops : AtomOps A) (keyAtom : String → Nat) (rv : V) (projSchema : RecordSchema)
    (a : State V sizes A) :
    ∀ (f : Form d V) (env : Env sizes A),
      formEnforcesSchema keyAtom false rv projSchema f = true →
      evalForm ops a a env f →
      ∃ pv : RVal (LeafVal sizes A H), rvalLiveTyped projSchema pv ∧ a rv = projRValToVal ops keyAtom pv
  | .conj f1 f2, env, hm, hf => by
      simp only [formEnforcesSchema, Bool.or_eq_true] at hm
      rcases hm with h1 | h2
      · exact formEnforcesSchema_init_sound ops keyAtom rv projSchema a f1 env h1 hf.1
      · exact formEnforcesSchema_init_sound ops keyAtom rv projSchema a f2 env h2 hf.2
  | .letBind val body, env, hm, hf =>
      formEnforcesSchema_init_sound ops keyAtom rv projSchema a body
        (push env (evalExprRec ops a a (fun _ => Val.err) env val)) hm hf
  | .eq lhs rhs, env, hm, hf => by
      simp only [formEnforcesSchema, Bool.false_eq_true, ↓reduceIte] at hm
      cases lhs with
      | var v =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          rcases hm with ⟨hv, hsc⟩
          subst hv
          obtain ⟨pv, htv, heq⟩ := exprMatchesSchema_sound ops keyAtom a a (fun _ => Val.err) env hsc
          exact ⟨pv, htv, hf.trans heq⟩
      | _ => cases hm
  | .truth _, _, hm, _ | .ofExpr _, _, hm, _ | .mem _ _, _, hm, _ | .subsetEq _ _, _, hm, _
  | .isFiniteSet _, _, hm, _ | .isABag _, _, hm, _ | .bagIn _ _, _, hm, _ | .sqSubseteq _ _, _, hm, _
  | .disj _ _, _, hm, _ | .neg _, _, hm, _ | .impl _ _, _, hm, _ | .iff _ _, _, hm, _
  | .ite _ _ _, _, hm, _ | .all _ _, _, hm, _ | .some _ _, _, hm, _ | .atomRel _ _, _, hm, _ => by
      cases hm

private theorem formEnforcesSchema_step_sound {d : Nat} {sizes : Fin d → Nat} {V A H : Type}
    [HasNatAtom A] [DecidableEq V]
    (ops : AtomOps A) (keyAtom : String → Nat) (rv : V) (projSchema : RecordSchema)
    (a b : State V sizes A)
    (hPrev : ∃ pv0 : RVal (LeafVal sizes A H), rvalLiveTyped projSchema pv0 ∧ a rv = projRValToVal ops keyAtom pv0) :
    ∀ (f : Form d V) (env : Env sizes A),
      formEnforcesSchema keyAtom true rv projSchema f = true →
      evalForm ops a b env f →
      ∃ pv : RVal (LeafVal sizes A H), rvalLiveTyped projSchema pv ∧ b rv = projRValToVal ops keyAtom pv
  | .conj f1 f2, env, hm, hf => by
      simp only [formEnforcesSchema, Bool.or_eq_true] at hm
      rcases hm with h1 | h2
      · exact formEnforcesSchema_step_sound ops keyAtom rv projSchema a b hPrev f1 env h1 hf.1
      · exact formEnforcesSchema_step_sound ops keyAtom rv projSchema a b hPrev f2 env h2 hf.2
  | .letBind val body, env, hm, hf =>
      formEnforcesSchema_step_sound ops keyAtom rv projSchema a b hPrev body
        (push env (evalExprRec ops a b (fun _ => Val.err) env val)) hm hf
  | .eq lhs rhs, env, hm, hf => by
      simp only [formEnforcesSchema, ↓reduceIte] at hm
      cases lhs with
      | primeVar v =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          rcases hm with ⟨hv, hrhs⟩
          subst hv
          cases rhs with
          | var u =>
              have hu : u = v := of_decide_eq_true hrhs
              subst hu
              rcases hPrev with ⟨pv0, ht0, heq0⟩
              exact ⟨pv0, ht0, hf.trans heq0⟩
          | _ =>
              obtain ⟨pv, htv, heq⟩ := exprMatchesSchema_sound ops keyAtom a b (fun _ => Val.err) env hrhs
              exact ⟨pv, htv, hf.trans heq⟩
      | _ => cases hm
  | .truth _, _, hm, _ | .ofExpr _, _, hm, _ | .mem _ _, _, hm, _ | .subsetEq _ _, _, hm, _
  | .isFiniteSet _, _, hm, _ | .isABag _, _, hm, _ | .bagIn _ _, _, hm, _ | .sqSubseteq _ _, _, hm, _
  | .disj _ _, _, hm, _ | .neg _, _, hm, _ | .impl _ _, _, hm, _ | .iff _ _, _, hm, _
  | .ite _ _ _, _, hm, _ | .all _ _, _, hm, _ | .some _ _, _, hm, _ | .atomRel _ _, _, hm, _ => by
      cases hm

/-- Kernel-decidable bijection check between `partialVar` and `partialOfVar`. -/
def partialVarOk {V : Type} [DecidableEq V] {PC : Nat}
    (partialVar : Fin PC → V) (partialOfVar : V → Option (Fin PC)) (v : V) : Bool :=
  match partialOfVar v with
  | some r => decide (partialVar r = v)
  | none => true

/-- Concrete state carrying retained non-partial coordinates `core`, full
    nested fixed-schema records `recs`, and whole-omitted hidden slots
    `wholeHidden`. -/
structure RawState {d : Nat} (sizes : Fin d → Nat) (V A H : Type) (PC WH : Nat) [HasNatAtom A] where
  core : State V sizes A
  recs : Fin PC → RVal (LeafVal sizes A H)
  wholeHidden : Fin WH → H

structure Model (d : Nat) (sizes : Fin d → Nat) (V A H : Type)
    (PC WH LL HC : Nat) [HasNatAtom A] [DecidableEq V] where
  ops : AtomOps A
  defaultHidden : H
  partialVar : Fin PC → V
  partialOfVar : V → Option (Fin PC)
  keyAtom : String → Nat
  partialSchema : Fin PC → RecordSchema
  liveOrigin : Fin LL → Fin PC × FieldPath
  liveSlot : Fin PC → FieldPath → Option (Fin LL)
  slotOrigin : Fin HC → Sum (Fin WH) (Fin PC × FieldPath)
  wholeSlot : Fin WH → Fin HC
  deadSlot : Fin PC → FieldPath → Option (Fin HC)
  schemaWellFormed : ∀ r : Fin PC,
    (partialSchema r).wellFormed = true ∧ (partialSchema r).hasLive = true ∧ (partialSchema r).hasDead = true
  liveOriginValid : ∀ i : Fin LL,
    (partialSchema (liveOrigin i).1).isLiveLeaf (liveOrigin i).2 = true ∧
    liveSlot (liveOrigin i).1 (liveOrigin i).2 = some i
  liveSlotComplete : ∀ r : Fin PC,
    allLiveMapped r liveSlot liveOrigin [] (partialSchema r) = true
  slotOriginValid : ∀ i : Fin HC,
    slotOriginOk partialSchema slotOrigin wholeSlot deadSlot i = true
  wholeSlotValid : ∀ w : Fin WH, slotOrigin (wholeSlot w) = .inl w
  deadSlotComplete : ∀ r : Fin PC,
    allDeadMapped r deadSlot slotOrigin [] (partialSchema r) = true
  partialVarLeft : ∀ r : Fin PC, partialOfVar (partialVar r) = some r
  partialVarRight : ∀ v : V, partialVarOk partialVar partialOfVar v = true
  initBranches : List (Branch d V)
  hiddenSeed : Fin initBranches.length → State V sizes A → List (Val sizes A) → (Fin HC → H)
  validatedInitShadowed : List ShadowedObl
  initBranchObls : Fin initBranches.length → List ShadowedObl
  initShadowedEval : Fin initBranches.length → State V sizes A → List (Val sizes A) → Nat → Nat → H
  stepBranches : List (Branch d V)
  hiddenUpdate : Fin stepBranches.length → State V sizes A → State V sizes A → List (Val sizes A) → (Fin HC → H) → (Fin HC → H)
  validatedStepShadowed : List ShadowedObl
  stepBranchObls : Fin stepBranches.length → List ShadowedObl
  stepShadowedEval : Fin stepBranches.length → State V sizes A → State V sizes A → List (Val sizes A) → (Fin HC → H) → Nat → Nat → H
  initMatchesSchema : ∀ (b : Fin initBranches.length) (r : Fin PC),
    formEnforcesSchema keyAtom false (partialVar r) (partialSchema r).projected (initBranches[b.val]'b.isLt).body = true
  stepMatchesSchema : ∀ (b : Fin stepBranches.length) (r : Fin PC),
    formEnforcesSchema keyAtom true (partialVar r) (partialSchema r).projected (stepBranches[b.val]'b.isLt).body = true
  initShadowedOk : ∀ b : Fin initBranches.length,
    shadowedBranchOk b.val (initBranches[b.val]'b.isLt).guardId (initBranchObls b) validatedInitShadowed = true
  stepShadowedOk : ∀ b : Fin stepBranches.length,
    shadowedBranchOk b.val (stepBranches[b.val]'b.isLt).guardId (stepBranchObls b) validatedStepShadowed = true
  obsForm : Form d V
  initObsForm : Form d V := .truth true
  constraintForm : Form d V := .truth true
  actionConstraintForm : Form d V := .truth true
  actionObsForm : Form d V := .truth true

namespace Model
variable {d : Nat} {sizes : Fin d → Nat} {V A H : Type} {PC WH LL HC : Nat}
  [HasNatAtom A] [DecidableEq V] (m : Model d sizes V A H PC WH LL HC)

def schemaValid (s : RawState sizes V A H PC WH) : Prop :=
  ∀ r : Fin PC, rvalLiveTyped (m.partialSchema r) (s.recs r)

abbrev ValidState := { s : RawState sizes V A H PC WH // m.schemaValid s }
abbrev Source := m.ValidState

def projectRecs (recs : Fin PC → RVal (LeafVal sizes A H)) : Fin PC → RVal (LeafVal sizes A H) :=
  fun r => projectVal (m.partialSchema r) (recs r)

def eraseRaw (s : RawState sizes V A H PC WH) : State V sizes A :=
  fun v =>
    match m.partialOfVar v with
    | some r => projRValToVal m.ops m.keyAtom (projectVal (m.partialSchema r) (s.recs r))
    | none => s.core v

def erase (s : m.ValidState) : State V sizes A :=
  m.eraseRaw s.val

def readLive (recs : Fin PC → RVal (LeafVal sizes A H)) : Fin LL → Option (LeafVal sizes A H) :=
  fun i => (recs (m.liveOrigin i).1).lookupLeaf (m.liveOrigin i).2

def extractHidden (s : RawState sizes V A H PC WH) : Fin HC → H :=
  fun i =>
    match m.slotOrigin i with
    | .inl w => s.wholeHidden w
    | .inr (r, p) =>
        match (s.recs r).lookupLeaf p with
        | some (.inr h) => h
        | _ => m.defaultHidden

def reconstructRecs (projRecs : Fin PC → RVal (LeafVal sizes A H)) (h : Fin HC → H) :
    Fin PC → RVal (LeafVal sizes A H) :=
  fun r =>
    reconstructVal
      (fun p => Sum.inr (match m.deadSlot r p with | some i => h i | none => m.defaultHidden))
      [] (m.partialSchema r) (projRecs r)

def mkRaw (a : State V sizes A) (projRecs : Fin PC → RVal (LeafVal sizes A H)) (h : Fin HC → H) :
    RawState sizes V A H PC WH :=
  ⟨a, m.reconstructRecs projRecs h, fun w => h (m.wholeSlot w)⟩

theorem schemaValid_mkRaw {a : State V sizes A}
    {projRecs : Fin PC → RVal (LeafVal sizes A H)}
    (hp : ∀ r : Fin PC, rvalLiveTyped (m.partialSchema r).projected (projRecs r))
    (h : Fin HC → H) :
    m.schemaValid (m.mkRaw a projRecs h) :=
  fun r => reconstructVal_liveTyped _ [] (hp r)

theorem project_reconstruct {a : State V sizes A}
    {projRecs : Fin PC → RVal (LeafVal sizes A H)}
    (hp : ∀ r : Fin PC, rvalLiveTyped (m.partialSchema r).projected (projRecs r))
    (h : Fin HC → H) :
    m.projectRecs (m.mkRaw a projRecs h).recs = projRecs := by
  funext r
  exact ErasureRule.project_reconstruct _ [] (m.schemaWellFormed r).2.1 (rvalLiveTyped_conforms (hp r))

theorem eraseRaw_mkRaw {a : State V sizes A}
    {projRecs : Fin PC → RVal (LeafVal sizes A H)}
    (hp : ∀ r : Fin PC, rvalLiveTyped (m.partialSchema r).projected (projRecs r))
    (hEq : ∀ r : Fin PC, a (m.partialVar r) = projRValToVal m.ops m.keyAtom (projRecs r))
    (h : Fin HC → H) :
    m.eraseRaw (m.mkRaw a projRecs h) = a := by
  funext v
  simp only [eraseRaw]
  cases hov : m.partialOfVar v with
  | none => rfl
  | some r =>
      have hv := m.partialVarRight v
      simp only [partialVarOk, hov, decide_eq_true_eq] at hv
      have hpr := congrFun (m.project_reconstruct (a := a) hp h) r
      simp only [projectRecs] at hpr
      dsimp only
      rw [hpr, ← hEq r, hv]

theorem live_sibling_reads_original (s : m.ValidState) :
    m.readLive (m.projectRecs s.val.recs) = m.readLive s.val.recs := by
  funext i
  exact lookupLeaf_project_live (m.liveOrigin i).2
    (rvalLiveTyped_conforms (s.property (m.liveOrigin i).1)) (m.liveOriginValid i).1

theorem domain_preserved (s : m.ValidState) (r : Fin PC) (p : FieldPath) :
    (s.val.recs r).domAt p = (m.partialSchema r).keysAt p :=
  domAt_eq_schemaKeys (rvalLiveTyped_conforms (s.property r)) p

theorem reconstruct_project_valid (s : m.ValidState) :
    m.reconstructRecs (m.projectRecs s.val.recs) (m.extractHidden s.val) = s.val.recs := by
  funext r
  apply reconstruct_project_eq _ [] (m.schemaWellFormed r).1 (rvalLiveTyped_conforms (s.property r))
  intro q hq
  obtain ⟨idx, hds, horig⟩ := allDeadMapped_lookup r m.deadSlot m.slotOrigin q [] (m.deadSlotComplete r) hq
  simp only [List.nil_append] at hds horig ⊢
  rw [hds]
  simp only [extractHidden, horig]
  obtain ⟨hv, hhv⟩ := lookupLeaf_dead_inr_of_liveTyped q (s.property r) hq
  simp [hhv]

theorem extract_reconstruct {a : State V sizes A}
    {projRecs : Fin PC → RVal (LeafVal sizes A H)}
    (hp : ∀ r : Fin PC, rvalLiveTyped (m.partialSchema r).projected (projRecs r))
    (h : Fin HC → H) :
    m.extractHidden (m.mkRaw a projRecs h) = h := by
  funext i
  simp only [extractHidden, mkRaw, reconstructRecs]
  have hsv := m.slotOriginValid i
  simp only [slotOriginOk] at hsv
  cases horig : m.slotOrigin i with
  | inl w =>
      rw [horig] at hsv
      have hw : m.wholeSlot w = i := of_decide_eq_true hsv
      simp [hw]
  | inr rp =>
      rcases rp with ⟨r, p⟩
      rw [horig] at hsv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsv
      have hlu := lookupLeaf_reconstruct_dead
        (fun q => Sum.inr (match m.deadSlot r q with | some j => h j | none => m.defaultHidden))
        p [] (rvalLiveTyped_conforms (hp r)) hsv.1
      simp only [List.nil_append, hsv.2] at hlu
      simp [hlu]

def initShadowed (b : Fin m.initBranches.length) (a : State V sizes A) (ws : List (Val sizes A)) : List (Option H) :=
  (m.initBranchObls b).map
    (evalValidatedShadowed b.val (m.initBranches[b.val]'b.isLt).guardId m.validatedInitShadowed (m.initShadowedEval b a ws))

def stepShadowed (b : Fin m.stepBranches.length) (a c : State V sizes A) (ws : List (Val sizes A)) (h : Fin HC → H) : List (Option H) :=
  (m.stepBranchObls b).map
    (evalValidatedShadowed b.val (m.stepBranches[b.val]'b.isLt).guardId m.validatedStepShadowed (m.stepShadowedEval b a c ws h))

theorem initShadowedValid (b : Fin m.initBranches.length) (a : State V sizes A) (ws : List (Val sizes A)) :
    allDefined (m.initShadowed b a ws) :=
  evalValidatedShadowed_allDefined _ _ _ _ _ (m.initShadowedOk b)

theorem stepShadowedValid (b : Fin m.stepBranches.length) (a c : State V sizes A) (ws : List (Val sizes A)) (h : Fin HC → H) :
    allDefined (m.stepShadowed b a c ws h) :=
  evalValidatedShadowed_allDefined _ _ _ _ _ (m.stepShadowedOk b)

def rawConcrete : System (RawState sizes V A H PC WH) where
  initial s :=
    ∃ (b : Fin m.initBranches.length) (ws : List (Val sizes A)),
      (∀ r : Fin PC, rvalLiveTyped (m.partialSchema r).projected (m.projectRecs s.recs r)) ∧
      evalBranchWithWitness m.ops (m.eraseRaw s) (m.eraseRaw s) emptyEnv
        (m.initBranches[b.val]'b.isLt).bounds ws (m.initBranches[b.val]'b.isLt).body ∧
      allDefined (m.initShadowed b (m.eraseRaw s) ws) ∧
      s = m.mkRaw (m.eraseRaw s) (m.projectRecs s.recs) (m.hiddenSeed b (m.eraseRaw s) ws)
  next s t :=
    ∃ (b : Fin m.stepBranches.length) (ws : List (Val sizes A)),
      (∀ r : Fin PC, rvalLiveTyped (m.partialSchema r).projected (m.projectRecs s.recs r)) ∧
      (∀ r : Fin PC, rvalLiveTyped (m.partialSchema r).projected (m.projectRecs t.recs r)) ∧
      evalBranchWithWitness m.ops (m.eraseRaw s) (m.eraseRaw t) emptyEnv
        (m.stepBranches[b.val]'b.isLt).bounds ws (m.stepBranches[b.val]'b.isLt).body ∧
      allDefined (m.stepShadowed b (m.eraseRaw s) (m.eraseRaw t) ws (m.extractHidden s)) ∧
      t = m.mkRaw (m.eraseRaw t) (m.projectRecs t.recs)
        (m.hiddenUpdate b (m.eraseRaw s) (m.eraseRaw t) ws (m.extractHidden s))
  safe s := evalForm m.ops (m.eraseRaw s) (m.eraseRaw s) emptyEnv m.obsForm

theorem schema_invariant {s : RawState sizes V A H PC WH} (hr : Reachable m.rawConcrete s) :
    m.schemaValid s := by
  induction hr with
  | initial hi =>
      rcases hi with ⟨_, _, hpt, _, _, hEq⟩
      rw [hEq]
      exact m.schemaValid_mkRaw hpt _
  | step _ hn _ =>
      rcases hn with ⟨_, _, _, hpt, _, _, hEq⟩
      rw [hEq]
      exact m.schemaValid_mkRaw hpt _

def concrete : System m.ValidState where
  initial s := m.rawConcrete.initial s.val
  next s t := m.rawConcrete.next s.val t.val
  safe s := m.rawConcrete.safe s.val

def erased : EquivRule.Model d sizes V A where
  ops := m.ops
  initForm := branchesToForm m.initBranches
  nextForm := branchesToForm m.stepBranches
  obsForm := m.obsForm
  initObsForm := m.initObsForm
  constraintForm := m.constraintForm
  actionConstraintForm := m.actionConstraintForm
  actionObsForm := m.actionObsForm

theorem shadowed_init_defined (s : m.ValidState) (b : Fin m.initBranches.length) (ws : List (Val sizes A)) :
    allDefined (m.initShadowed b (m.erase s) ws) :=
  m.initShadowedValid b (m.erase s) ws

theorem shadowed_step_defined (s t : m.ValidState) (b : Fin m.stepBranches.length) (ws : List (Val sizes A)) :
    allDefined (m.stepShadowed b (m.erase s) (m.erase t) ws (m.extractHidden s.val)) :=
  m.stepShadowedValid b (m.erase s) (m.erase t) ws (m.extractHidden s.val)

private theorem lift_init_branch {a : State V sizes A} {b : Fin m.initBranches.length} {ws : List (Val sizes A)}
    (hb : evalBranchWithWitness m.ops a a emptyEnv (m.initBranches[b.val]'b.isLt).bounds ws (m.initBranches[b.val]'b.isLt).body) :
    ∃ s : m.ValidState, m.concrete.initial s ∧ m.erase s = a := by
  obtain ⟨env', hbody⟩ := evalBranchWithWitness_body m.ops a a _ _ _ _ hb
  have hex : ∀ r : Fin PC, ∃ pv : RVal (LeafVal sizes A H),
      rvalLiveTyped (m.partialSchema r).projected pv ∧ a (m.partialVar r) = projRValToVal m.ops m.keyAtom pv :=
    fun r => formEnforcesSchema_init_sound m.ops m.keyAtom (m.partialVar r) (m.partialSchema r).projected a
      _ env' (m.initMatchesSchema b r) hbody
  let projRecs : Fin PC → RVal (LeafVal sizes A H) := fun r => Classical.choose (hex r)
  have hp : ∀ r : Fin PC, rvalLiveTyped (m.partialSchema r).projected (projRecs r) :=
    fun r => (Classical.choose_spec (hex r)).1
  have hEq : ∀ r : Fin PC, a (m.partialVar r) = projRValToVal m.ops m.keyAtom (projRecs r) :=
    fun r => (Classical.choose_spec (hex r)).2
  let h := m.hiddenSeed b a ws
  let sRaw := m.mkRaw a projRecs h
  let s : m.ValidState := ⟨sRaw, m.schemaValid_mkRaw hp h⟩
  have he : m.eraseRaw sRaw = a := m.eraseRaw_mkRaw hp hEq h
  have hpr : m.projectRecs sRaw.recs = projRecs := m.project_reconstruct hp h
  refine ⟨s, ⟨b, ws, ?_, ?_, ?_, ?_⟩, he⟩
  · intro r; rw [hpr]; exact hp r
  · rw [he]; exact hb
  · rw [he]; exact m.initShadowedValid b a ws
  · rw [he, hpr]

private theorem lift_step_branch {s : m.ValidState} {bState : State V sizes A}
    {b : Fin m.stepBranches.length} {ws : List (Val sizes A)}
    (hb : evalBranchWithWitness m.ops (m.erase s) bState emptyEnv
      (m.stepBranches[b.val]'b.isLt).bounds ws (m.stepBranches[b.val]'b.isLt).body) :
    ∃ t : m.ValidState, m.concrete.next s t ∧ m.erase t = bState := by
  obtain ⟨env', hbody⟩ := evalBranchWithWitness_body m.ops (m.erase s) bState _ _ _ _ hb
  have hex : ∀ r : Fin PC, ∃ pv : RVal (LeafVal sizes A H),
      rvalLiveTyped (m.partialSchema r).projected pv ∧ bState (m.partialVar r) = projRValToVal m.ops m.keyAtom pv := by
    intro r
    have hPrev : ∃ pv0 : RVal (LeafVal sizes A H),
        rvalLiveTyped (m.partialSchema r).projected pv0 ∧ m.erase s (m.partialVar r) = projRValToVal m.ops m.keyAtom pv0 := by
      refine ⟨m.projectRecs s.val.recs r, projectVal_liveTyped (s.property r), ?_⟩
      simp only [erase, eraseRaw, m.partialVarLeft r, projectRecs]
    exact formEnforcesSchema_step_sound m.ops m.keyAtom (m.partialVar r) (m.partialSchema r).projected
      (m.erase s) bState hPrev _ env' (m.stepMatchesSchema b r) hbody
  let projRecs : Fin PC → RVal (LeafVal sizes A H) := fun r => Classical.choose (hex r)
  have hp : ∀ r : Fin PC, rvalLiveTyped (m.partialSchema r).projected (projRecs r) :=
    fun r => (Classical.choose_spec (hex r)).1
  have hEq : ∀ r : Fin PC, bState (m.partialVar r) = projRValToVal m.ops m.keyAtom (projRecs r) :=
    fun r => (Classical.choose_spec (hex r)).2
  let h' := m.hiddenUpdate b (m.erase s) bState ws (m.extractHidden s.val)
  let tRaw := m.mkRaw bState projRecs h'
  let t : m.ValidState := ⟨tRaw, m.schemaValid_mkRaw hp h'⟩
  have he : m.eraseRaw tRaw = bState := m.eraseRaw_mkRaw hp hEq h'
  have hpr : m.projectRecs tRaw.recs = projRecs := m.project_reconstruct hp h'
  refine ⟨t, ⟨b, ws, fun r => projectVal_liveTyped (s.property r), ?_, ?_, ?_, ?_⟩, he⟩
  · intro r; rw [hpr]; exact hp r
  · rw [he]; exact hb
  · rw [he]; exact m.stepShadowedValid b (m.erase s) bState ws (m.extractHidden s.val)
  · rw [he, hpr]; rfl

theorem erasure_certificate : Certificate m.concrete m.erased.concrete m.erase := by
  constructor
  · intro a
    constructor
    · intro hi
      obtain ⟨b, ws, hb⟩ := (exists_branch_iff_branchesToForm m.ops a a emptyEnv m.initBranches).mpr hi
      exact m.lift_init_branch hb
    · rintro ⟨s, ⟨b, ws, _, hb, _, _⟩, rfl⟩
      exact (exists_branch_iff_branchesToForm m.ops (m.erase s) (m.erase s) emptyEnv m.initBranches).mp ⟨b, ws, hb⟩
  · intro s bState
    constructor
    · intro hn
      obtain ⟨b, ws, hb⟩ := (exists_branch_iff_branchesToForm m.ops (m.erase s) bState emptyEnv m.stepBranches).mpr hn
      exact m.lift_step_branch hb
    · rintro ⟨t, ⟨b, ws, _, _, hb, _, _⟩, rfl⟩
      exact (exists_branch_iff_branchesToForm m.ops (m.erase s) (m.erase t) emptyEnv m.stepBranches).mp ⟨b, ws, hb⟩
  · intro s
    rfl

noncomputable def reduced := m.erased.reduced
def project (s : m.ValidState) := EquivRule.project (m.erase s)

theorem certificate : Certificate m.concrete m.reduced m.project :=
  compose (p := m.erase) (q := EquivRule.project) m.erasure_certificate m.erased.certificate

theorem orbit_key_equivalent (s t : m.ValidState) :
    m.project s = m.project t ↔ Orbit (m.erase s) (m.erase t) := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (show (orbits V sizes A).r (m.erase s) (m.erase t) from h)

theorem optimization_correct :
    (∀ s, Reachable m.concrete s → m.concrete.safe s) ↔
    (∀ a, Reachable m.reduced a → m.reduced.safe a) := safety_iff m.certificate

theorem specification_correct :
    (∀ s, Reachable (withStuttering m.concrete) s → m.concrete.safe s) ↔
    (∀ a, Reachable (withStuttering m.reduced) a → m.reduced.safe a) := by
  simpa only [stuttering_reachable_iff] using m.optimization_correct

theorem counterexample_lifts {a} (ha : Reachable m.reduced a) (bad : ¬ m.reduced.safe a) :
    ∃ s, Reachable m.concrete s ∧ m.project s = a ∧ ¬ m.concrete.safe s := by
  obtain ⟨s, hs, he⟩ := reachable_backward m.certificate ha
  refine ⟨s, hs, he, ?_⟩
  intro good
  apply bad
  rw [← he]
  exact (m.certificate.observe s).mp good

theorem deadlock_preserved (s : m.ValidState) :
    (¬ ∃ t, m.concrete.next s t) ↔ (¬ ∃ a, m.reduced.next (m.project s) a) := by
  constructor
  · intro noStep ⟨a, ha⟩
    obtain ⟨t, ht, _⟩ := (m.certificate.next s a).mp ha
    exact noStep ⟨t, ht⟩
  · intro noStep ⟨t, ht⟩
    exact noStep ⟨m.project t, (m.certificate.next s (m.project t)).mpr ⟨t, ht, rfl⟩⟩

def constrainedConcrete : ConstrainedSystem m.ValidState where
  toSystem := m.concrete
  initSafe s := m.erased.constrainedConcrete.initSafe (m.erase s)
  constraint s := m.erased.constrainedConcrete.constraint (m.erase s)
  actionConstraint s t := m.erased.constrainedConcrete.actionConstraint (m.erase s) (m.erase t)
  actionSafe s t := m.erased.constrainedConcrete.actionSafe (m.erase s) (m.erase t)

theorem erasure_constrained_certificate :
    ConstrainedCertificate m.constrainedConcrete m.erased.constrainedConcrete m.erase := by
  refine ⟨m.erasure_certificate.initial, m.erasure_certificate.next, m.erasure_certificate.observe,
    fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · intro s bState
    constructor
    · rintro ⟨hn, hc, hac⟩
      obtain ⟨b, ws, hb⟩ := (exists_branch_iff_branchesToForm m.ops (m.erase s) bState emptyEnv m.stepBranches).mpr hn
      obtain ⟨t, ht, he⟩ := m.lift_step_branch hb
      refine ⟨t, ht, ?_, ?_, he⟩
      · simp only [constrainedConcrete, he]; exact hc
      · simp only [constrainedConcrete, he]; exact hac
    · rintro ⟨t, ⟨b, ws, _, _, hb, _, _⟩, hc, hac, rfl⟩
      exact ⟨(exists_branch_iff_branchesToForm m.ops (m.erase s) (m.erase t) emptyEnv m.stepBranches).mp ⟨b, ws, hb⟩, hc, hac⟩
  · intro s bState
    constructor
    · intro h hn
      obtain ⟨b, ws, hb⟩ := (exists_branch_iff_branchesToForm m.ops (m.erase s) bState emptyEnv m.stepBranches).mpr hn
      obtain ⟨t, ht, he⟩ := m.lift_step_branch hb
      have hsafe := h t ht he
      simp only [constrainedConcrete, he] at hsafe
      exact hsafe
    · intro h t ⟨b, ws, _, _, hb, _, _⟩ rfl
      exact h ((exists_branch_iff_branchesToForm m.ops (m.erase s) (m.erase t) emptyEnv m.stepBranches).mp ⟨b, ws, hb⟩)

noncomputable def constrainedReduced := m.erased.constrainedReduced

theorem constrained_certificate :
    ConstrainedCertificate m.constrainedConcrete m.constrainedReduced m.project :=
  composeConstrained (p := m.erase) (q := EquivRule.project)
    m.erasure_constrained_certificate m.erased.constrained_certificate

end Model
end
end TlxOptimization.ErasedEquivRule
