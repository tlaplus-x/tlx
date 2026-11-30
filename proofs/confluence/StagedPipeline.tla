---- MODULE StagedPipeline ----
EXTENDS Naturals

CONSTANTS Workers

VARIABLES pc, quota, shared

Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ quota = [w \in Workers |-> 2]
  /\ shared = 0

\* Deterministic local staging step: strictly decreases phase rank (`prep -> ready`)
\* and commutes with every other worker's actions.
Prep(w) ==
  /\ pc[w] = "prep"
  /\ pc' = [pc EXCEPT ![w] = "ready"]
  /\ UNCHANGED <<quota, shared>>

\* Deterministic local countdown step: strictly decreases `quota[w]` while in `ready`.
Drain(w) ==
  /\ pc[w] = "ready"
  /\ quota[w] > 0
  /\ quota' = [quota EXCEPT ![w] = quota[w] - 1]
  /\ UNCHANGED <<pc, shared>>

\* Shared state commit: reads and writes `shared`, so it is NOT a tau action.
Commit(w) ==
  /\ pc[w] = "ready"
  /\ quota[w] = 0
  /\ shared' = (shared + 1) % 3
  /\ pc' = [pc EXCEPT ![w] = "prep"]
  /\ quota' = [quota EXCEPT ![w] = 2]

Next ==
  \E w \in Workers : Prep(w) \/ Drain(w) \/ Commit(w)

TypeOK ==
  /\ pc \in [Workers -> {"prep", "ready"}]
  /\ quota \in [Workers -> Nat]
  /\ shared \in 0..2

Safety == shared < 3
====
