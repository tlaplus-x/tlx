---- MODULE ExtremumFolds ----
EXTENDS Integers, FiniteSets, Folds, Bags, BagsExt

CONSTANT Node
VARIABLE score

Maximum(S) ==
  LET Max[T \in SUBSET S] ==
        IF T = {} THEN -1
                  ELSE LET n == CHOOSE n \in T : TRUE
                           rmax == Max[T \ {n}]
                       IN IF n >= rmax THEN n ELSE rmax
  IN Max[S]

Minimum(S) ==
  LET Min[T \in SUBSET S] ==
        IF T = {} THEN 10
                  ELSE LET n == CHOOSE n \in T : TRUE
                           rmin == Min[T \ {n}]
                       IN IF n <= rmin THEN n ELSE rmin
  IN Min[S]

Init == score = [n \in Node |-> 0]

Next ==
  \E n \in Node :
    /\ score[n] < 2
    /\ score' = [score EXCEPT ![n] = @ + 1]

Inv ==
  /\ Maximum({score[n] : n \in Node}) <= 2
  /\ Minimum({score[n] : n \in Node}) >= 0
  /\ FoldBag(LAMBDA p, q : IF p >= q THEN p ELSE q, -1, BagOfAll(LAMBDA n : score[n], SetToBag(Node)))
       = Maximum({score[n] : n \in Node})
  /\ FoldBag(LAMBDA p, q : IF p <= q THEN p ELSE q, 10, BagOfAll(LAMBDA n : score[n], SetToBag(Node)))
       = Minimum({score[n] : n \in Node})
====
