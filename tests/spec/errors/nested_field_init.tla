---- MODULE nested_field_init ----
\* A record's missing field in the initial predicate: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0 /\ [a |-> 1].b = 0
Next == x < 2 /\ x' = x + 1
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
