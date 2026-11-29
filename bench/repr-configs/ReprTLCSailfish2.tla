---- MODULE ReprTLCSailfish2 ----
EXTENDS TLCSailfish2

\* Bound the number of DAG vertices in the bounded representative
\* configuration: with four rounds the reachable DAGs otherwise grow past a
\* million states per level.  The upstream StateConstraint still applies.
BoundedStateConstraint == StateConstraint /\ Cardinality(vs) <= 13
====
