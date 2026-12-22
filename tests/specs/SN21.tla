---- MODULE SN21 ----
\* A function on 0..1 (Map shape) and a function on two strings in a
\* membership test: at n = 1 (domain 0..1, size 2) the equal-size domains
\* compare 0 against "a" with fallible TLC comparison and fail on State 3
\* (3 generated/distinct, depth 3, exit 76), matching TLC.
EXTENDS Naturals
VARIABLES n, f
Init == n = 0 /\ f = <<>>
Next == /\ n < 4
        /\ n' = n + 1
        /\ f' = [i \in 0..n |-> n]
Inv == f \notin {<<>>, [i \in {"a", "b"} |-> 0]} \/ n = 0
====
