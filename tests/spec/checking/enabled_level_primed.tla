\* The state ENABLED looks for is of no behavior: its level is 1, as TLC has it.
---- MODULE enabled_level_primed ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == ENABLED (x' = 1 /\ TLCGet("level")' = 1)
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
