---- MODULE nested_tuple_init ----
\* A tuple's index out of bounds in the initial predicate: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0 /\ <<1>>[x + 7] = 0
Next == x < 2 /\ x' = x + 1
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
