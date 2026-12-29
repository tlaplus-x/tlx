---- MODULE CachedQuorum ----
EXTENDS Naturals, FiniteSets

CONSTANT Nodes
VARIABLES votes, cfg, cachedQuorum

IsQuorum(S, C) == 2 * Cardinality(S) > Cardinality(C)

Init ==
    /\ votes = [n \in Nodes |-> {}]
    /\ cfg = [n \in Nodes |-> Nodes]
    /\ cachedQuorum = [n \in Nodes |-> IsQuorum({}, Nodes)]

CastVote(n, v) ==
    /\ v \notin votes[n]
    /\ votes' = [votes EXCEPT ![n] = @ \cup {v}]
    /\ UNCHANGED cfg
    /\ cachedQuorum' = [cachedQuorum EXCEPT ![n] = IsQuorum(votes[n] \cup {v}, cfg[n])]

Restart(n) ==
    /\ votes[n] /= {}
    /\ votes' = [votes EXCEPT ![n] = {}]
    /\ UNCHANGED cfg
    /\ cachedQuorum' = [cachedQuorum EXCEPT ![n] = FALSE]

Next ==
    \/ \E n \in Nodes, v \in Nodes : CastVote(n, v)
    \/ \E n \in Nodes : Restart(n)

QuorumConsistent ==
    \A n \in Nodes : cachedQuorum[n] => 2 * Cardinality(votes[n]) > Cardinality(cfg[n])
====
