---- MODULE AliasMissingBad ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Bad == x # 0
====
