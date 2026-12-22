---- MODULE nested_field_inv ----
\* A record's missing field in an invariant: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == [a |-> 1].b = 0
====
INIT Init
NEXT Next
INVARIANT Inv
