---- MODULE ConfluenceSubgroup ----
EXTENDS Naturals, TLC

CONSTANTS Node, Loop, n1, n2, n3, l1, l2, l3

VARIABLES pc, nodeColor, shared

Owner == (l1 :> n1) @@ (l2 :> n2) @@ (l3 :> n3)

Init ==
    /\ pc = [l \in Loop |-> "start"]
    /\ nodeColor = [n \in Node |-> 0]
    /\ shared = 0

\* Deterministic local tau step per loop process: advances `pc[l]` from "start"
\* to "ready" without touching shared state or other loops' slots.
StepLoop(l) ==
    /\ pc[l] = "start"
    /\ pc' = [pc EXCEPT ![l] = "ready"]
    /\ nodeColor' = [nodeColor EXCEPT ![Owner[l]] = 1]
    /\ UNCHANGED shared

\* Shared step: reads and updates `shared`, resetting the loop to "start".
Commit(l) ==
    /\ pc[l] = "ready"
    /\ shared' = (shared + nodeColor[Owner[l]]) % 3
    /\ pc' = [pc EXCEPT ![l] = "start"]
    /\ UNCHANGED nodeColor

Next ==
    \E l \in Loop : StepLoop(l) \/ Commit(l)

TypeOK ==
    /\ pc \in [Loop -> {"start", "ready"}]
    /\ nodeColor \in [Node -> 0..1]
    /\ shared \in 0..2

Safety == shared < 3
====
