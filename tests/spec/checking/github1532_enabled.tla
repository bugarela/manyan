---- MODULE github1532_enabled ----
\* SANY's test model Github1532En: as Github1532, within ENABLED (tlaplus#1532).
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
       /\ ENABLED (f[1] /\ y' = 1)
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
