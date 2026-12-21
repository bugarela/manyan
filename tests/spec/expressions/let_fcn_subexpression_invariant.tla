---- MODULE let_fcn_subexpression_invariant ----
\* As let_fcn_subexpression, the domain an invariant reads.
EXTENDS Integers
VARIABLE x
D(k) == LET f[n \in 1..k] == n + 7 IN f[1]
Init == x = 1
Next == x < 5 /\ x' = x + 1
Inv == x \in D(3)!:!f!1
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
