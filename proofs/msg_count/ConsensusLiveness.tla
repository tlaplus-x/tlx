---- MODULE ConsensusLiveness ----
EXTENDS TLC, Naturals, FiniteSets

CONSTANTS Proc, Values
VARIABLES pc, val, bcast, rcvd

vars == <<pc, val, bcast, rcvd>>
Msg == [type : {"propose"}, v : Values, sndr : Proc]
Sym == Permutations(Proc) \cup Permutations(Values)

Init ==
  /\ val \in [Proc -> Values]
  /\ pc = [p \in Proc |-> "propose"]
  /\ bcast = {}
  /\ rcvd = [p \in Proc |-> {}]

Propose(p) ==
  /\ pc[p] = "propose"
  /\ bcast' = bcast \cup {[type |-> "propose", v |-> val[p], sndr |-> p]}
  /\ pc' = [pc EXCEPT ![p] = "wait"]
  /\ UNCHANGED <<val, rcvd>>

Recv(p) ==
  /\ \E m \in bcast \ rcvd[p] :
       rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
  /\ UNCHANGED <<pc, val, bcast>>

Decide(p) ==
  /\ pc[p] = "wait"
  /\ \E v \in Values : Cardinality({m \in rcvd[p] : m.type = "propose" /\ m.v = v}) >= 2
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED <<val, bcast, rcvd>>

Next ==
  \E p \in Proc : Propose(p) \/ Recv(p) \/ Decide(p)

Spec ==
  /\ Init
  /\ [][Next]_vars
  /\ WF_vars(Next)

TypeOK ==
  /\ val \in [Proc -> Values]
  /\ pc \in [Proc -> {"propose", "wait", "done"}]
  /\ bcast \subseteq Msg
  /\ rcvd \in [Proc -> SUBSET Msg]
  /\ \A p \in Proc : rcvd[p] \subseteq bcast

EventuallyDone == <>(\A p \in Proc : pc[p] = "done")
====
