---- MODULE TemporalSubgroup ----
EXTENDS Naturals
CONSTANTS Node, n1, n2, n3
VARIABLES token, active

vars == <<token, active>>

NextNode ==
  [n \in Node |->
    CASE n = n1 -> n2
      [] n = n2 -> n3
      [] n = n3 -> n1]

Init ==
  /\ token \in Node
  /\ active = [n \in Node |-> n = token]

Pass ==
  /\ token' = NextNode[token]
  /\ active' = [active EXCEPT ![token] = FALSE, ![NextNode[token]] = TRUE]

Toggle(n) ==
  /\ n # token
  /\ active' = [active EXCEPT ![n] = ~@]
  /\ UNCHANGED token

Next ==
  \/ Pass
  \/ \E n \in Node : Toggle(n)

Spec == Init /\ [][Next]_vars /\ WF_vars(Pass)

TypeOK ==
  /\ token \in Node
  /\ active \in [Node -> BOOLEAN]

TokenHolderActive ==
  active[token] = TRUE

PassInfinitelyOften == []<>(<<Pass>>_vars)
====
