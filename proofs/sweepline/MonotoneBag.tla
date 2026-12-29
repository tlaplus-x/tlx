---- MODULE MonotoneBag ----
EXTENDS Naturals, FiniteSets, Bags

CONSTANTS Keys
VARIABLES ledger, epoch

Init ==
  /\ ledger = EmptyBag
  /\ epoch = 0

AddKey(k) ==
  /\ epoch < 2
  /\ ledger' = ledger (+) SetToBag({k})
  /\ epoch' = epoch + 1

Next == \E k \in Keys : AddKey(k)

TypeOK ==
  /\ IsABag(ledger)
  /\ epoch \in 0..2
  /\ Cardinality(DOMAIN ledger) <= Cardinality(Keys)
====
