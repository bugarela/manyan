\* An action constraint reads a lazy function's definition in the current
\* state and, primed, in the next: two values, not one kept for both.
---- MODULE kept_definition_constraint ----
EXTENDS Integers, TLC
VARIABLE x
D == x < 1
Init == x = 0
Next == x < 2 /\ x' = x + 1
I == x < 2
AC == TLCSet(1, 0) /\ (x = 0 => [n \in 1..3 |-> D][1] /\ ~([n \in 1..3 |-> D][1])')
====
INIT Init
NEXT Next
INVARIANT I
ACTION_CONSTRAINT AC
CHECK_DEADLOCK FALSE
