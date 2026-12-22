---- MODULE nested_domain_inv ----
\* A function applied outside its domain in an invariant: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == [i \in {1} |-> i][x + 5] = 0
====
INIT Init
NEXT Next
INVARIANT Inv
