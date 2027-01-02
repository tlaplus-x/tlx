---- MODULE AliasMissingRenamed ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Viz == [y |-> x]
Bad == x # 0
====
