---- MODULE nested_div_next ----
\* Division by zero in the next-state relation: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = 1 \div (x - x)
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
