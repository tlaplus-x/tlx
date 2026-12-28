---- MODULE PartialTemporalSubgroup ----
EXTENDS Naturals
CONSTANTS Node, n1, n2, n3
VARIABLES token, hops

vars == <<token, hops>>

NextNode ==
  [n \in Node |->
    CASE n = n1 -> n2
      [] n = n2 -> n3
      [] n = n3 -> n1]

Init ==
  /\ token \in Node
  /\ hops = [n \in Node |-> 0]

Pass ==
  /\ token' = NextNode[token]
  /\ hops' = [n \in Node |-> IF n = token THEN (IF hops[n] < 2 THEN hops[n] + 1 ELSE 0) ELSE hops[n]]

BumpAll ==
  /\ \A n \in Node : hops[n] < 2
  /\ hops' = [n \in Node |-> hops[n] + 1]
  /\ UNCHANGED token

Next == (Pass \/ BumpAll) /\ token' \in Node

Spec == Init /\ [][Next]_vars /\ WF_vars(Pass)

TypeOK ==
  /\ token \in Node
  /\ hops \in [Node -> 0..2]

PassInfinitelyOften == []<>(<<Pass>>_vars)
====
