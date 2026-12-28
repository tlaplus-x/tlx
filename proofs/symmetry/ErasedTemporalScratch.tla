---- MODULE ErasedTemporalScratch ----
EXTENDS Integers
VARIABLES pc, bus

vars == <<pc, bus>>

Params == [mode |-> "fast"]

Init ==
  /\ pc = 0
  /\ bus = [val |-> 0, tag |-> "init"]

Advance ==
  /\ pc < 2
  /\ bus' = [val |-> pc + 1, tag |-> IF "MaxEpoch" \in DOMAIN Params THEN "epoch" ELSE "step"]
  /\ pc' = bus'.val

Reset ==
  /\ pc = 2
  /\ pc' = 0
  /\ UNCHANGED bus

Next == Advance \/ Reset

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

TypeOK ==
  /\ pc \in 0..2
  /\ bus \in [val: Int, tag: {"init", "step", "epoch"}]

AlwaysReturns == []<>(pc = 0)
AlwaysReachesTwo == []<>(pc = 2)
====
