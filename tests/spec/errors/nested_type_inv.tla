---- MODULE nested_type_inv ----
\* A type error: a number plus a string in an invariant: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x + "a" = 0
====
INIT Init
NEXT Next
INVARIANT Inv
