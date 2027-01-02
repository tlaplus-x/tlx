---- MODULE AliasFailing ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Viz == [y |-> 1 \div 0]
Bad == x # 0
====
