\* An operator's parameter is an instance's x + 0: the next state's where primed.
---- MODULE let_reads_instance ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ y' = y
Inv == x < 2
M == INSTANCE Reads WITH v <- x + 0
Step == M!Step
====
INIT Init
NEXT Next
INVARIANT Inv
ACTION_CONSTRAINT Step
CHECK_DEADLOCK FALSE
