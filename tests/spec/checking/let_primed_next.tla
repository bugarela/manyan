---- MODULE let_primed_next ----
\* A LET's definition of state level, primed in a step and read unprimed: no step is lost.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \in 0..3 /\ LET a == <<x, 0>> IN a'[1] = a[1] + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
