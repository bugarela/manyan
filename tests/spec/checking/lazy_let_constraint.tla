---- MODULE lazy_let_constraint ----
\* An action constraint that reads a LET's function primed and then unprimed keeps every step.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Con == LET g == [n \in 1..3 |-> n + x] IN g[1]' = g[1] + 1
Inv == x < 2
====
INIT Init
NEXT Next
INVARIANT Inv
ACTION_CONSTRAINT Con
CHECK_DEADLOCK FALSE
