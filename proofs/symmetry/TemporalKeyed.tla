---- MODULE TemporalKeyed ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES pc, round

vars == <<pc, round>>

Init ==
  /\ pc = [p \in Proc |-> "idle"]
  /\ round = 0

Step(p) ==
  /\ pc[p] = "idle"
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ round' = round

Reset ==
  /\ \A p \in Proc : pc[p] = "done"
  /\ pc' = [p \in Proc |-> "idle"]
  /\ round' = IF round < 2 THEN round + 1 ELSE 0

AnyStep == \E p \in Proc : Step(p)

Next == AnyStep \/ Reset

Spec == Init /\ [][Next]_vars /\ WF_vars(AnyStep) /\ WF_vars(Reset)

TypeOK ==
  /\ pc \in [Proc -> {"idle", "done"}]
  /\ round \in 0..2

EventuallyAllDone == []<>(\A p \in Proc : pc[p] = "done")
EventuallyReset == []<>(round = 0)
====
