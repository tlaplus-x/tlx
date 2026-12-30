---- MODULE TupleTwoTags ----
EXTENDS Naturals, FiniteSets

CONSTANTS Proc, Values
VARIABLES pc, sent, rcvd

Init ==
    /\ pc = [p \in Proc |-> "init"]
    /\ sent = {}
    /\ rcvd = [p \in Proc |-> {}]

Send(p) ==
    /\ pc[p] = "init"
    /\ \E k \in {"A", "B"} :
       \E v \in Values :
        /\ sent' = sent \cup {<<k, v, p>>}
        /\ pc' = [pc EXCEPT ![p] = "sent"]
        /\ UNCHANGED rcvd

Receive(p) ==
    /\ \E msg \in sent :
        /\ ~(msg \in rcvd[p])
        /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {msg}]
        /\ UNCHANGED <<pc, sent>>

Decide(p) ==
    /\ pc[p] = "sent"
    /\ \E v \in Values :
        /\ Cardinality({m \in rcvd[p] : m[1] = "A" /\ m[2] = v}) >= 2
        /\ pc' = [pc EXCEPT ![p] = "done"]
        /\ UNCHANGED <<sent, rcvd>>

Next == \E p \in Proc : Send(p) \/ Receive(p) \/ Decide(p)

IndStrengthens == \A p \in Proc : rcvd[p] \subseteq sent

TypeOK == \A p \in Proc : pc[p] \in {"init", "sent", "done"}

====
