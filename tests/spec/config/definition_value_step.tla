---- MODULE definition_value_step ----
\* As definition_value_calls, of a recursive one in a step and an invariant.
EXTENDS Integers
VARIABLE x
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)
Init == x = 0
Next == x < Sum(3) /\ x' = x + 1
Inv == x < Sum(1)
====
INIT Init
NEXT Next
INVARIANT Inv
CONSTANT Sum = 2
CHECK_DEADLOCK FALSE
