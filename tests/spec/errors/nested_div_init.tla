---- MODULE nested_div_init ----
\* Division by zero in the initial predicate: TLC's nested expressions, where it was evaluating.
EXTENDS Integers
VARIABLE x
Init == x = 0 /\ 1 \div (x - x) = 0
Next == x < 2 /\ x' = x + 1
Inv == TRUE
====
INIT Init
NEXT Next
INVARIANT Inv
