---- MODULE nested_field_next ----
\* A record's missing field in the next-state relation: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = [a |-> 1].b
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
