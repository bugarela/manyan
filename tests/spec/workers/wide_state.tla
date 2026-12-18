---- MODULE wide_state ----
\* A state with more successors than the workers' claim table holds a
\* quarter of (make test-claims) is followed by a level they expand in
\* parts of at least one state.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' \in 1..2000
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
