---- MODULE github1532 ----
\* SANY's test model Github1532: a function of a state's values, applied in a later step, is its value in
\* the state it was made in (tlaplus#1532).
EXTENDS Naturals
VARIABLES x, f, y

Init ==
    /\ x = 0
    /\ y = 0
    /\ f = [i \in UNION {1..2} |-> x = 0]

Next ==
    \/ /\ x = 0
       /\ x' = 1
       /\ UNCHANGED <<f, y>>
    \/ /\ x = 1
       /\ f[1]
       /\ y' = 1
       /\ UNCHANGED <<x, f>>
    \/ UNCHANGED <<x, f, y>>

Inv == y = 0
\* Omit f. Fingerprinting f materializes it and hides the bug.
View == <<x, y>>
====
INIT Init
NEXT Next
VIEW View
INVARIANT Inv
