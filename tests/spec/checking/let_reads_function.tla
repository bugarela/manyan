\* A LET's name of a function's value: read in the state, primed in the next.
---- MODULE let_reads_function ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ y' = y
Inv == x < 2
F == [n \in 1..3 |-> n + x]
Step == LET a == F[2] IN a' = a + 1
====
INIT Init
NEXT Next
INVARIANT Inv
ACTION_CONSTRAINT Step
CHECK_DEADLOCK FALSE
