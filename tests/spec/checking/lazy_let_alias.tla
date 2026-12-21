---- MODULE lazy_let_alias ----
\* An ALIAS whose LET's function is read primed and then unprimed.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 2
View == LET g == [n \in 1..3 |-> n + x] IN [then |-> g[1]', now |-> g[1]]
====
INIT Init
NEXT Next
INVARIANT Inv
ALIAS View
CHECK_DEADLOCK FALSE
