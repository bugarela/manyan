---- MODULE enabled_fcn_outside_domain ----
\* Under ENABLED, a function constructor applied outside its domain is
\* the same error as anywhere else.
VARIABLES x, b
Init == x = 0 /\ b = FALSE
Next == x = 0 /\ x' = 1 /\ b' = ENABLED ([i \in {1} |-> i = 2][2])
Inv == b = FALSE
====
INIT Init
NEXT Next
INVARIANT Inv
