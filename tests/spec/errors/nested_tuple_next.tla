---- MODULE nested_tuple_next ----
\* A tuple's index out of bounds in the next-state relation: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = <<1>>[x + 7]
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
