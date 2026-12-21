---- MODULE lazy_let_choice ----
\* As lazy_let_init, of an argument read after each choice of x'.
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 1
Set(g) == x' \in {1, 2} /\ y' = g[1]'
Next == Set([n \in 1..3 |-> n + x])
Inv == y = x + 1
====
INIT Init
NEXT Next
INVARIANT Inv
