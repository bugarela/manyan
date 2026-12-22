---- MODULE nested_tuple_inv ----
\* A tuple's index out of bounds in an invariant: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == <<1>>[x + 7] = 0
====
INIT Init
NEXT Next
INVARIANT Inv
