---- MODULE AliasParameterized ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Viz(a) == [y |-> a]
Bad == x # 0
====
