---- MODULE constant_invariant_no_initial ----
\* A constant invariant that fails to evaluate is checked on each state,
\* as any other: with no initial state, never.
VARIABLE x
Init == x \in {}
Next == x' = x
Inv == CHOOSE b \in BOOLEAN : FALSE
====
INIT Init
NEXT Next
INVARIANT Inv
