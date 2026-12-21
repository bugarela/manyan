---- MODULE spec_next_param_action ----
\* An operator's parameter as the next-state relation, with fairness of
\* it, and a LET inside: each part sees the arguments.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x < 3 THEN x + 1 ELSE x
Fair(A, v) == LET B == A IN [][B]_v /\ WF_v(B)
Spec == Init /\ Fair(Next, x)
Done == <>(x = 3)
====
SPECIFICATION Spec
PROPERTY Done
