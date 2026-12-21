\* An instanced module's action made FALSE is never taken.
---- MODULE value_of_instance_action ----
VARIABLE x
I == INSTANCE Lib WITH y <- x
Init == x = 0
Next == I!Inc \/ I!Crash
Inv == x # 99
====
CONSTANT Crash = [Lib] FALSE
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
