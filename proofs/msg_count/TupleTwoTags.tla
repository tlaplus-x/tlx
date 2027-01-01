---- MODULE TupleTwoTags ----
EXTENDS Naturals, FiniteSets

CONSTANTS N
VARIABLES pc, bcast, rcvd

Proc == 1..N
Msg == {"echo", "ready"} \X Proc \X Proc

Init ==
  /\ pc = [p \in Proc |-> "init"]
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]

SendEcho(p) ==
  /\ pc[p] = "init"
  /\ \E q \in Proc :
       bcast' = bcast \cup {<<"echo", q, p>>}
  /\ pc' = [pc EXCEPT ![p] = "sent"]
  /\ UNCHANGED rcvd

Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] :
       rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, bcast>>

Decide(p) ==
  /\ pc[p] = "sent"
  /\ \E q \in Proc : Cardinality({m \in rcvd[p] : m[1] = "echo" /\ m[2] = q}) >= 2
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED <<bcast, rcvd>>

Next ==
  (\E p \in Proc : SendEcho(p) \/ Recv(p) \/ Decide(p))
  \/ UNCHANGED <<pc, bcast, rcvd>>

TypeOK ==
  /\ pc \in [Proc -> {"init", "sent", "done"}]
  /\ bcast \subseteq Msg
  /\ rcvd \in [Proc -> SUBSET Msg]
  /\ \A p \in Proc : rcvd[p] \subseteq bcast
====
