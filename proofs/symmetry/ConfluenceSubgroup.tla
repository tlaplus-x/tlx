---- MODULE ConfluenceSubgroup ----
EXTENDS Naturals, TLC

CONSTANTS Worker, Slot, w1, w2, w3, s1, s2, s3

VARIABLES pc, quota, shared

\* Coupled bijection between Worker and Slot: breaks full S_3 x S_3 while
\* preserving the diagonal subgroup Aut(Worker, Slot) of order 6.
Assigned == w1 :> s1 @@ w2 :> s2 @@ w3 :> s3

Init ==
  /\ pc = [w \in Worker |-> "prep"]
  /\ quota = [s \in Slot |-> 2]
  /\ shared = 0

\* Deterministic local staging step: decreases phase rank (`prep -> drain`).
Prep(w) ==
  /\ pc[w] = "prep"
  /\ pc' = [pc EXCEPT ![w] = "drain"]
  /\ UNCHANGED <<quota, shared>>

\* Deterministic local drain step referencing coupled constant `Assigned[w]`:
\* decreases `quota[Assigned[w]]` and transitions `drain -> ready` on the last unit.
Drain(w) ==
  /\ pc[w] = "drain"
  /\ quota[Assigned[w]] \in 1..2
  /\ quota[Assigned[w]] > 0
  /\ quota' = [quota EXCEPT ![Assigned[w]] = quota[Assigned[w]] - 1]
  /\ pc' = [pc EXCEPT ![w] = IF quota[Assigned[w]] = 1 THEN "ready" ELSE "drain"]
  /\ UNCHANGED shared

\* Shared-state commit: reads and writes `shared`, so it is NOT a tau action.
Commit(w) ==
  /\ pc[w] = "ready"
  /\ shared' = (shared + 1) % 3
  /\ pc' = [pc EXCEPT ![w] = "prep"]
  /\ quota' = [quota EXCEPT ![Assigned[w]] = 2]

Next ==
  \E w \in Worker : Prep(w) \/ Drain(w) \/ Commit(w)

TypeOK ==
  /\ pc \in [Worker -> {"prep", "drain", "ready"}]
  /\ quota \in [Slot -> Nat]
  /\ shared \in 0..2

Safety == shared < 3
====
