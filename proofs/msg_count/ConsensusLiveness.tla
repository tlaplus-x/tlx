---- MODULE ConsensusLiveness ----
EXTENDS Naturals, FiniteSets

CONSTANTS Proc, Values
VARIABLES pc, sent, rcvd

vars == <<pc, sent, rcvd>>

Init ==
    /\ pc = [p \in Proc |-> "init"]
    /\ sent = {}
    /\ rcvd = [p \in Proc |-> {}]

Send(p) ==
    /\ pc[p] = "init"
    /\ \E v \in Values :
        /\ sent' = sent \cup {[val |-> v, sndr |-> p]}
        /\ pc' = [pc EXCEPT ![p] = "sent"]
        /\ UNCHANGED rcvd

Receive(p) ==
    /\ \E msg \in sent \ rcvd[p] :
        /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {msg}]
        /\ UNCHANGED <<pc, sent>>

Decide(p) ==
    /\ pc[p] = "sent"
    /\ \E v \in Values :
        /\ Cardinality({m \in rcvd[p] : m.val = v}) >= 2
        /\ pc' = [pc EXCEPT ![p] = "done"]
        /\ UNCHANGED <<sent, rcvd>>

Next == \E p \in Proc : Send(p) \/ Receive(p) \/ Decide(p)

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

IndStrengthens == \A p \in Proc : rcvd[p] \subseteq sent

TypeOK == \A p \in Proc : pc[p] \in {"init", "sent", "done"}

EventuallyAllDecided == <>(\A p \in Proc : pc[p] = "done")

====
