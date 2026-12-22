---- MODULE nested_div_inv ----
\* Division by zero in an invariant: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == 1 \div (x - x) = 0
====
INIT Init
NEXT Next
INVARIANT Inv
