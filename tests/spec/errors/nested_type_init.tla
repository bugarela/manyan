---- MODULE nested_type_init ----
\* A type error: a number plus a string in the initial predicate: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0 /\ x + "a" = 0
Next == x < 2 /\ x' = x + 1
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
