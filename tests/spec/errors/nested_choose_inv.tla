---- MODULE nested_choose_inv ----
\* Choose with nothing to choose in an invariant: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == CHOOSE i \in {} : TRUE = 0
====
INIT Init
NEXT Next
INVARIANT Inv
