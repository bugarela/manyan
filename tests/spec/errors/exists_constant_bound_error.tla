---- MODULE exists_constant_bound_error ----
\* A constant \E bound in the next-state action that fails to evaluate is
\* an error of the step.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == \E p \in {[a \in {1} |-> 1][2]} : x' = p
====
INIT Init
NEXT Next
