---- MODULE nested_type_next ----
\* A type error: a number plus a string in the next-state relation: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + "a"
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
