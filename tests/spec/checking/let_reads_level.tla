\* A LET's name of TLCGet("level"): one more where primed.
---- MODULE let_reads_level ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ y' = y
Inv == x < 2
T == INSTANCE TLC
Step == LET l == T!TLCGet("level") IN l' = l + 1
====
INIT Init
NEXT Next
INVARIANT Inv
ACTION_CONSTRAINT Step
CHECK_DEADLOCK FALSE
