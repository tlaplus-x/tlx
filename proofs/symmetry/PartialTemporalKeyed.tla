---- MODULE PartialTemporalKeyed ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES pc, delta, pkgs, round

vars == <<pc, delta, pkgs, round>>

Init ==
  /\ pc = [p \in Proc |-> "idle"]
  /\ delta = [i \in Proc |-> [j \in Proc |-> 0]]
  /\ pkgs = {[k |-> p, age |-> 0] : p \in Proc}
  /\ round = 0

Step(p) ==
  /\ pc[p] = "idle"
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ delta' = [delta EXCEPT ![p] = [j \in Proc |-> delta[p][j] + 1]]
  /\ pkgs' = {[k |-> x.k, age |-> IF x.k = p THEN x.age + 1 ELSE x.age] : x \in pkgs}
  /\ round' = round

Reset ==
  /\ \A p \in Proc : pc[p] = "done"
  /\ pc' = [p \in Proc |-> "idle"]
  /\ delta' = [i \in Proc |-> [j \in Proc |-> 0]]
  /\ pkgs' = {[k |-> p, age |-> 0] : p \in Proc}
  /\ round' = IF round < 2 THEN round + 1 ELSE 0

AnyStep == \E p \in Proc : Step(p)

Next == (AnyStep \/ Reset) /\ round' <= 2

Spec == Init /\ [][Next]_vars /\ WF_vars(AnyStep) /\ WF_vars(Reset)

TypeOK ==
  /\ pc \in [Proc -> {"idle", "done"}]
  /\ round \in 0..2

EventuallyAllDone == []<>(\A p \in Proc : pc[p] = "done")
EventuallyReset == []<>(round = 0)
====
