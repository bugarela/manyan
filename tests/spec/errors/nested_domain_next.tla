---- MODULE nested_domain_next ----
\* A function applied outside its domain in the next-state relation: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = [i \in {1} |-> i][x + 5]
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
