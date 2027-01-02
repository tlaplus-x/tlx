---- MODULE AliasFailingState ----
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = 5
Next == x' = x + 1 /\ y' = y
Inv == x < 3
Viz == [display |-> IF x = 1 THEN 1 \div 0 ELSE x]
====
