---- MODULE nested_choose_next ----
\* Choose with nothing to choose in the next-state relation: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = CHOOSE i \in {} : TRUE
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
