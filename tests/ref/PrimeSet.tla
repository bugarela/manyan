---- MODULE PrimeSet ----
\* A set expression primed: Ids' is the next state's Ids.
EXTENDS Naturals, FiniteSets
VARIABLES n, s
Ids == UNION {[p : {i}, k : 1 .. n] : i \in {1, 2}}
Init == n = 0 /\ s = {}
Next == n < 2 /\ n' = n + 1 /\ s' \in SUBSET (Ids' \X {0}) /\ Cardinality(s') <= 1
TypeOK == s \subseteq Ids \X {0}
Small == n < 2 \/ s = {}
====
