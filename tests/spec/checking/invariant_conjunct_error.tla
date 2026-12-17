---- MODULE invariant_conjunct_error ----
\* (FuzzTLA) A conjunct that fails in a state where y is unchanged: the
\* conjuncts are checked one by one there, and the failure is the
\* invariant's, not the TRUE of the conjunct before it.
\* options: -deadlock
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = 0
Next == x < 1 /\ x' = x + 1 /\ y' = y
A == (CHOOSE t \in {<<TRUE>>} : x = 0)[1]
Inv == y = 0 /\ (A <=> A)
====
INIT Init
NEXT Next
INVARIANT Inv
