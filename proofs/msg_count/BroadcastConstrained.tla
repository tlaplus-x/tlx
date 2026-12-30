---- MODULE BroadcastConstrained ----
EXTENDS Naturals, FiniteSets

CONSTANTS Proc
VARIABLES pc, bcast, rcvd

vars == <<pc, bcast, rcvd>>
Msg == [type : {"echo", "ready"}, sndr : Proc]

Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]

SendEcho(p) ==
  /\ pc[p] = "init"
  /\ bcast' = bcast \cup {[type |-> "echo", sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ UNCHANGED rcvd

Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] :
       rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, bcast>>

Decide(p) ==
  /\ pc[p] = "sent"
  /\ Cardinality({m \in rcvd[p] : m.type = "echo"}) >= 2
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED <<bcast, rcvd>>

Next ==
  (\E p \in Proc : SendEcho(p) \/ Recv(p) \/ Decide(p))
  \/ UNCHANGED vars

TypeOK ==
  /\ pc \in [Proc -> {"init", "sent", "done"}]
  /\ bcast \subseteq Msg
  /\ rcvd \in [Proc -> SUBSET Msg]
  /\ \A p \in Proc : rcvd[p] \subseteq bcast

StateLimit == \A p \in Proc : Cardinality(rcvd[p]) <= 2
MonoRecv == \A p \in Proc : Cardinality(rcvd'[p]) >= Cardinality(rcvd[p])
StepSafety == [][\A p \in Proc : pc[p] = "done" => pc'[p] = "done"]_vars
====
