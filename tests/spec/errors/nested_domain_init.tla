---- MODULE nested_domain_init ----
\* A function applied outside its domain in the initial predicate: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0 /\ [i \in {1} |-> i][x + 5] = 0
Next == x < 2 /\ x' = x + 1
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
