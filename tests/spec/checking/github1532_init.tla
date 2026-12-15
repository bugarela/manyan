---- MODULE github1532_init ----
\* SANY's test model Github1532Init: as Github1532, in the initial predicate (tlaplus#1532).
EXTENDS Naturals
VARIABLES x, f, y

Init ==
    /\ x = 1
    /\ f = [i \in UNION {1..2} |-> i = x]
    /\ f[1]
    /\ y = 1

Next == UNCHANGED <<x, f, y>>
Inv == y = 0
====
INIT Init
NEXT Next
INVARIANT Inv
